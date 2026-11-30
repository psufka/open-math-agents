import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 144889093+70025173 := by decide +kernel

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

private def hit5Block0 (q : ℕ) : Bool := packedDemand 0x212455e4247574847a7b908f2e8211926042208c08437321085db021096e64211ccc84053f907f64020fe42841f886483ebd79077af220ef09a41cf284838aca10708a220e01a241aa1d08353c7106a13420cd1d04198b088330a81065f4b20c83aa418fbfc831e2d106370220c3590417d74082f85c905e45b20b71f6416870082c4779056bd920a9cd24152af08283f5104fe69209f85c413c6e08274b6104b9bf q 6 0 48
private def hit5Block1 (q : ℕ) : Bool := packedDemand 0x2198684432ffa8865de410cb923219579a4327af88648dc90c849c2188402430652c860c1590bfbdb217351242de0e085b97010b70be216c18642d5a9885aa0090b2f23216592e42bfd70857b7b90af4d9215e95242bc8d085750810ad3bc215899a42add2485565790a9cb42150f6e42a0a80852c0510a50fa21465d042898e084f998109e423213720c426b15484d2409098ceb212fae842588a484a989109463f q 6 0 48
private def hit5Block2 (q : ℕ) : Bool := packedDemand 0x220dff244190f4882f6d11059c7220ab284414678881be69101db521f890643ef97487ddf410fbbb821f495a43e6b2c87c8a190f73be21edd8c43da5c487b3a610f575121ea2ac43c50e08789d690f0ad721dfd6043bd29487769590eec7321d5bae43ab0f487548510e97d121c50c8438731887011510de9be21b9ace436cd5886d7a210d8c4921b0ea24358c6886b16690d09e821a029a433be5c86701810cdd5a q 6 0 48
private def hit5Block3 (q : ℕ) : Bool := packedDemand 0x229ad52452be708a50429148abe228b5ee4514f9c8a26e7913fb58227ec3a44f9c4089e9d7913d10a227670444ebd0889c7ec113728e226c33a44d80ac89a8d0913442d2267f7c44caa508992ce11322f7226128a44c161c89660e9124e602241ad8447d40488f283111da9c223a1ee446fcc488db2d911a9e42234e1c44691a488c99a11182d7222fbbe445ece888a6351111683222077c443f9b08869f4110b678 q 6 0 48
private def hit5Block4 (q : ℕ) : Bool := packedDemand 0x2315e54462afdc8c4d5f1188ada230c79a4615d6c8c22b49183bd423056a245fc8488bf655917dd9422fa0a845e77988bc3f011746ae22e832e45c33548b794f116e31d22dc08e45b6bc88b6ce6916c2d722d7d6a45af0408b2e741165a4322c779645870e08b0d8c11614be22c1a424581f308aff64115efb122bc04645738188adc849158ecd22b1af8455ceac8aad9f91556ff22a642045451908a7bcb114f4fa q 6 0 48
private def hit5Block5 (q : ℕ) : Bool := packedDemand 0x23a8556474b6048e965291d288923a3cd4473c5648e5c9091c7e92238f27a47188ec8e309111c47d5238651c46fdfb88ddcd691b9621237078c46c47d88d84f211b0159235adaa46b46b08d68c011ab96523533e6469cb988d390511a5cb4234b102469522c8d24b511a45d5234638c468c3608d088c919fe86233e464467b46c8ce1fb919a6872330cec465a8e48ca8e691917252321b88463c0608c77b0118c267 q 6 0 48
private def hit5Block6 (q : ℕ) : Bool := packedDemand 0x2447d82488931890fa7f921b276243159a485e86090b1d992131d5242192c483db70907ac5920dcba2417e1c482a0bc904fd21206ff72407d70480f98c900bd59200ab923fa1e647f11088fddfb11f6da423ed5fe47d8d9c8faf1611f3bbe23e723247cd3f48f8ba891f007223defce47b99c88f641d11e8dab23d160c47a19448f38aa11e6d9623c1402477f9148ef28491d92df23afa60475d5ec8eaa4711d4577 q 6 0 48
private def hit5Block7 (q : ℕ) : Bool := packedDemand 0x24cf854499c7cc933689926654224c9584498d5ec9305ff925d64a24b8e66496f26892d6f2125a93024b4c8c4961acc92bf9c9256f3e24ab48249554a8928b4e925046024a0040492bcb4923ae992474f7248c5b4490d2cc92189d124140624802e648fcba491e5ee123c6e4247831e48ea5d091ad1092354ba24643aa48bd51c9177f7922d3b5245893c48ad28c91575e922aa39245534c489692091242b12241dc q 6 0 48
private def hit5Block8 (q : ℕ) : Bool := packedDemand 0x258e94a4b196f8962ecd12c53b825889924b0b2ac9613d992c250e258207c4b0290c9603cf12be90d257a1ec4ae99c895962892b0f83255f0f04ab56cc95698712abb1725570e44aaac7095515592a72e4254c79a4a93a049520a812a1bba2538e5e4a5c84094b32a12957ab2527b124a3ebb894634d1289098251039c4a165a0940677127e7f624fcd4249f088493dc24927afe424f564249e57309375ea926ce65 q 6 0 48
private def hit5Block9 (q : ℕ) : Bool := packedDemand 0x2635c1c4c5c77498acb91314977262227e4c4395498866a130eec2261ce904c37eac9868a91309ffd26113ee4c1a0bc9830ab93048c52601dd84bf6f9097e51012fbe7425f52664be089897902c92f074d25d9bc44bac8689744f212e781e25cde904b97558972c8b12e342725c2d6e4b8492096fac092d8cd525aba1c4b49308968d4292d17c7259f0684b3cb7096785d12cd6a22598f164b2de4096569312c74d5 q 6 0 48
private def hit5Block10 (q : ℕ) : Bool := packedDemand 0x26de74e4db29e09b558f936a60826cef244d9a2ac9b2b52936478e26c7ec64d8be609b1550136232626c41024d84cac9ae9f1935a95f26b01524d5ed509ab19c93553ab26a89284d4bcf89a8c2f93503622694b304d25a049a44a09341ea7268281a4ce702899ba7e9335d64266b5304cd6a3899a5c093336572662fe64cc4cc0997eed932f4492658c1c4cb127099544f132967f264a7c84c83f6c98f57e931b2d1 q 6 0 48
private def hit5Block11 (q : ℕ) : Bool := packedDemand 0x277e40c4efb7a89def9013bd03e27792cc4eedae89dd86a13b722e276b8be4ed0fcc9d934193b1142275d46a4ea33909d358e13a65ca2746c3a4e8d7c49cff32139ded1273aeae4e705849ce092939bcf227371f84e6a9189cb9071395d90271b9164e3433c9c5bc99388cd1270f6164e1c8d49c302193837142702a6a4e041a09bff979378fc226f1a3a4ddc9489bb7d6937511c26e698a4dc6ad09b86bc1370257 q 6 0 48
private def hit5Block12 (q : ℕ) : Bool := packedDemand 0x28450565084cb8a1070b941be5f283255e5041510a0779f140eda0281bd12502e980a05706140a8f528100dc501eee8a02128140412b2801b4e4fdf9049fb79513f478127e6ac84fb15cc9f614e93ea88527d3ccc4fa65b89f38aa93e5c5827c59564f7fa389ef56113dc7d127aefd44f46b809e8b0e93cf750279b3d84f323ec9e63c493cc3a627971fe4f2ae2c9e48f913c89e02790a004f1d38c9e2b6893c23ec q 6 0 48
private def hit5Block13 (q : ℕ) : Bool := packedDemand 0x28fdb5e51fb43ca3e55f1478bfb28ee2be51d8590a3a633947472f28e4c8451c72e8a37f9a946fa3d28def3051a0070a3136c945f4f328bc41a517826ca2dcd394546e028a7576514a5c0a290859451255289d648511ec38a23468944449a2887214510e378a2151a9440151287b48850eb4cca1d2611439924286f0ee50dd3eca1b2f21432600286075e50b7de0a15d40142b92b284fb56509d61ca11fd01423826 q 6 0 48
private def hit5Block14 (q : ℕ) : Bool := packedDemand 0x29c5a4453796e8a6d3d794d989829b147e535eca0a6b48494d28ed29a34885338994a6449994c830d29901305318880a62fbd94c5ca5298ae9a530ec4ca61c3714c2bfc29856305307004a60b0d94c1104297c79252f6518a5e0a614ba93a296e50e52d7204a58da794aed14295c2ec52ab9b8a539fa149d75529300f0525c1f4a4b309949636e2925fc0524ae80a48358948ddfb291811652287e8a42faf9482f98 q 6 0 48
private def hit5Block15 (q : ℕ) : Bool := packedDemand 0x2a962b65524ebcaa3e6815474452a88c145511260aa144d1540a092a7db6454e0d94a9996695321982a600f654bc764a97074152d96e2a592e654b0de0a95f84952a4e72a519a05498930a92fd3951e82b2a373545463ba0a8ba261514f6e2a29438544a4bca88fd3951127f2a20444543f4a8a829999504dde2a06b865405944a8023714fef4429f5a6c53cf6a0a78aa114ee69729cfbf6539ba50a735df14e4787 q 6 0 48
private def hit5Block16 (q : ℕ) : Bool := packedDemand 0x2b3e462567c554ace9e6959b0232b320c856601d8acbee895943422b27bda5649748ac87df158d1182b104a6561baacac253a1582b1b2afe28455fa29cabeb53157ca2f2af8f1455f12d0abd54e157a3222af40fa55e6e14abcb181577e152ae3a6255bd9d8ab6248156835e2ace3d2558f800ab1774956167d2abb866557700caadd8b15594092ab13785561c5caaafb715538542a9e0025533888aa65be954b81c q 6 0 48
private def hit5Block17 (q : ℕ) : Bool := packedDemand 0x2c467dc588b820b10f78961d9f82c3824e5869044b07cb1960f1cb2c1de4c5831df4b03a6b16052112c03da258065a8aff26f95f98652bee6da57dc860af715915ebb092bcff7a579dd30af247b95e47852bc570e57833d8aef84f95d64542ba694e57448a8ae81b415cdc5b2b8f51c57194e4ae140b95c006e2b7dca256ef25caddda115b8cea2b6fcc056d5d4cada92d95b2a422b62a8a569432cad0c9f15a075b q 6 0 48
private def hit5Block18 (q : ℕ) : Bool := packedDemand 0x2d3cf985a66d48b4ba8296939852d230d05a3c56cb46a77168cc632d1396c5a1e8e4b435911679a632ceceb659cde50b397979666b202cc5608598716cb2f89f165e48d2cb7f3c5962d28b2c0a69655a402cab2c85955520b2a33f1652d2f2ca3c3059460c8b27442964e5e02c956a259297f0b246f096483ab2c7665458ec214b1c98a96340da2c67d6a58b65b0b14d7d16285402c4e528589bce8b12f4296243e9 q 6 0 48
private def hit5Block19 (q : ℕ) : Bool := packedDemand 0x2e308d45c5a920b8a64e1712d322e1e6b25c362f4b857469708da02e0cd265c07d20b7f5dd16fe77a2df85165bd6cbcb78d9c96f18942ddf6485baa3a4b7049796e03092dbc4385b74c14b6dd8796db6172db66e45b6afe0b6cdfe96d96022db23265b43080b6775816c61722d88dac5afcfc0b5f28496bdce52d74dfc5ae7e10b5c7c496b25bd2d600e85ab983cb56b7c16a7fc02d4a9fc5a94614b510fb16a21be q 6 0 48
private def hit5Block20 (q : ℕ) : Bool := packedDemand 0x2f2ad445e47898bc8dc0978fe112f0eb085e1d0bcbc1b6f177d5f22ef5dca5dd3460bb878697709b82edf5425dbc674bb40d117636be2ebf9985d79f3cbad1389758a052ea06c25d36794ba61ef974a1942e9055a5d201dcba2cb517454722e86e045d0938cba0ae6173e2482e636aa5cbd120b973eb172d7db2e59ed45ca7e8cb94b9f172927b2e4fa4c5c9b83cb922ac97240042e44fd25c8616cb8f8a0971d32f q 6 0 48
private def hit5Block21 (q : ℕ) : Bool := packedDemand 0x303fed6607a6c4c0eb829819ecd30324f2603f638c077729806972300bba8600e6acc015f717fffb92ffd5785fe33c8bfbeed97efcd62fdd9b65fb5f78bf41b217e830f2fcb8ae5f95d7cbed92817dad682fb57ec5f6a04cbec7fc17d806a2fa8a3c5f3495cbe3b4d97c42f12f881985efd0b8bdc3ab97b71512f6da6a5ed3e24bd9c5517b36052f6603e5ec8420bd803917af15b2f5867c5ea9738bcda9e1797daf q 6 0 48
private def hit5Block22 (q : ℕ) : Bool := packedDemand 0x31a2fc66344a38c67d3998c56f431804b062ffef0c5ecf918bd1813178bc662ead1cc5d0dd18af1d2314d8be6299394c52a7518a4eef3149500628b6e4c4f58f1891a5f311ff86623bf20c46d659889df63110bf861f7aa8c3d5801870b4630daa8861b19e8c3505c9869e1430d380a619e620c315a6985332630a481e613d120c272df184beb1309234060fabc8c1f40e183c3e53073dda60c9034c152a5982771c q 6 0 48
private def hit5Block23 (q : ℕ) : Bool := packedDemand 0x32cdc526596784cb21ed99602a932ba8dc656dbf8cacae4194efcb3291dbe651bd30ca33e919457d73289ada6501814c9f705993c5553274fca64e2550c9a40719346b9326056064a838cc93fe319258b93240828647865cc8c9691917ccc3227734644e3d4c884a4190ceb931f077263d4c04c7a81598f361331e57e863c9bf0c7460e18e0d5a31bdbbe637ac24c6e36918d677a31aca0a6351a34c6937d18d1f80 q 6 0 48
private def hit5Block24 (q : ℕ) : Bool := packedDemand 0x340e22c6815f68cfebad99f9e1c33ec85467bcae0cf78b199e6abf33c11e4677da5ccef3ea99dc0c833b6cf66752698ce8b6099ce4db339714c672a63cce51d499ca104338e2ae670db20cdd3b119b7fb933677f866c30d4cd7ed599aebc8335ad3c66b4698cd4a4819a64e3332abdc6654c60cc977099929e93311e12661ffc8cc3d4e9986282330033c65fbbc8cbecfa9976a6732e92f465c89b4cb8abd9971356 q 6 0 48
private def hit5Block25 (q : ℕ) : Bool := packedDemand 0x35d2fbe6b9e9bcd6f8f11ad825435ab3dc6b54940d695a19ac8b6b357bfd26ac18acd553661aa7fbf354b58e6a9590cd50ef91a9d0d035366c06a57a98d43f681a86434350a8726a07004d3fcc21a7ea6d34f557e69c66b8d387b89a6e7c834dcd4c69ab1f0d352059a6744434c736a694fba4d24bcb9a467d03484a8e68dfd9cd1ab809a332753465fa0689f628d0f8ef9a1ddd0343b9c4686b4d4d07eeb9a07cd2 q 6 0 48
private def hit5Block26 (q : ℕ) : Bool := packedDemand 0x379ff6a6f311a4de57b61bc51a23783a2e6eaa794dd38531ba0293373ffdc6e567c4dc5d2f9b89d7137126a46dfd33cdbf9bd1b7c52236cf3d86d83b6cdaf3e71b5e2d636b7ca46d59c68da9c6f9b51b6f36905586d0837cd9ffe11b3d8b5367a77a6cf39a0d9e6219b3bc483676c9a6cd864cd9a93e1b312ce365f9906cb05f0d95dcb1b2ac7f365037a6c99c84d9275a9b103b5361d3266c29be0d7a0eb1ae9a84 q 6 0 48
private def hit5Block27 (q : ℕ) : Bool := packedDemand 0x3a4400e7444874e827021d01a803a016d273b4930e7559f9cea64739abfca7339b14e65f2f9cbfac3397ac7e72d4330e599ae1ca0b3d393d75472790c0e4ea1a9c9bf38392d4d272311b0e44cd51c82c7838f736271d77d4e387981c6200438bb16a712c9c4e251ad1c36569386b9bc70cb4c4e0fbeb1c1e1fb382aca07047860dff45e9bf3bcc37e6cee6fc7970df4b5e9be572937c53166f73cc0dedb621bd275e q 6 0 48
private def hit5Block28 (q : ℕ) : Bool := packedDemand 0x3d13baa7a23cb0f3ff0d9e790e93ce3c447988d58f272b29e4be343c82dc478b5930f160a79e291a23c2b88e784b200f05de41dfd7253beec7277d3cb0ef4d741de2f683ba6b8c771e8b0ee32131dc28da3b845e876fc288eddb099dabb473b41cac765f558ecb42c9d7f9e83aec5a475d6500eb94c99d6b8db3aae6987554ee4eaa61f9d536493a858f675038a8e9f38e9d385503a665b274b1d64e963021d2773f q 6 0 48
private def hit5Block29 (q : ℕ) : Bool := packedDemand 0x429971484eaf1908fb4520f8ab441dc96e839330d066f9820ad01740893ac8108a9501725a202dc4340558f8805dc8500651820020393fd6b847f6a358fec9ec9fd360f3f71ca47eba154fcc0ef1f8e1c73f1b2787e2a63cfb63a19f58e263eace327d58884fa5c151f4b2d53e935747cd2e38f9490c9f22bca3e39c007c62d94f813219ef80463defde27b8673cf6622b1ec948f3d716727ad90b0f5af9a1e9501b q 6 0 48
private def hit5Block30 (q : ℕ) : Bool := packedDemand 0x13b957da6bc2ec4b3982295f1a2926e1cea4c5e7b48792429096e3920d74ea3a67a046f57608d91a3918855823064b345887428ab79fd12d150a2464b04489f6688843b5106dc921e1a33435e586869870d0d2663218e7a44308e7e85b88750b1c13214f297 q 6 0 30
private def hit5 (q : ℕ) : Bool := (if q < 21907335 then (if q < 19022300 then (if q < 17872504 then (if q < 17385023 then hit5Block0 q else (if q < 17620314 then hit5Block1 q else hit5Block2 q)) else (if q < 18399847 then (if q < 18150650 then hit5Block3 q else hit5Block4 q) else (if q < 18695543 then hit5Block5 q else hit5Block6 q))) else (if q < 20382295 then (if q < 19690709 then (if q < 19320421 then hit5Block7 q else hit5Block8 q) else (if q < 20034257 then hit5Block9 q else hit5Block10 q)) else (if q < 21116966 then (if q < 20718572 then hit5Block11 q else hit5Block12 q) else (if q < 21507992 then hit5Block13 q else hit5Block14 q)))) else (if q < 26025856 then (if q < 23732670 then (if q < 22677339 then (if q < 22329372 then hit5Block15 q else hit5Block16 q) else (if q < 23217129 then hit5Block17 q else hit5Block18 q)) else (if q < 24739247 then (if q < 24236847 then hit5Block19 q else hit5Block20 q) else (if q < 25327388 then hit5Block21 q else hit5Block22 q))) else (if q < 29173598 then (if q < 27294930 then (if q < 26678102 then hit5Block23 q else hit5Block24 q) else (if q < 28220036 then hit5Block25 q else hit5Block26 q)) else (if q < 32067611 then (if q < 30570303 then hit5Block27 q else hit5Block28 q) else (if q < 34927255 then hit5Block29 q else hit5Block30 q)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 144889093 17070315 hit5) (upCost.drop 0) 5 52954858 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan hit5 (downCost.drop 18) 3 41364219 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan hit5 (downCost.drop 18) 2 28392311 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan hit5 (downCost.drop 17) 3 41364219 0 = false := by
  change scan hit5 (12971908 :: downCost.drop 18) 3 41364219 0 = false
  exact scan_reassemble hit5 12971908 (downCost.drop 18) 3 41364219 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan hit5 (downCost.drop 17) 2 28535458 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan hit5 (downCost.drop 16) 3 41364219 0 = false := by
  change scan hit5 (12828761 :: downCost.drop 17) 3 41364219 0 = false
  exact scan_reassemble hit5 12828761 (downCost.drop 17) 3 41364219 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan hit5 (downCost.drop 16) 2 28776189 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan hit5 (downCost.drop 15) 3 41364219 0 = false := by
  change scan hit5 (12588030 :: downCost.drop 16) 3 41364219 0 = false
  exact scan_reassemble hit5 12588030 (downCost.drop 16) 3 41364219 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan hit5 (downCost.drop 15) 2 28863796 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan hit5 (downCost.drop 14) 3 41364219 0 = false := by
  change scan hit5 (12500423 :: downCost.drop 15) 3 41364219 0 = false
  exact scan_reassemble hit5 12500423 (downCost.drop 15) 3 41364219 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan hit5 (downCost.drop 14) 2 29362060 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan hit5 (downCost.drop 13) 3 41364219 0 = false := by
  change scan hit5 (12002159 :: downCost.drop 14) 3 41364219 0 = false
  exact scan_reassemble hit5 12002159 (downCost.drop 14) 3 41364219 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan hit5 (downCost.drop 13) 2 29474565 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan hit5 (downCost.drop 12) 3 41364219 0 = false := by
  change scan hit5 (11889654 :: downCost.drop 13) 3 41364219 0 = false
  exact scan_reassemble hit5 11889654 (downCost.drop 13) 3 41364219 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan hit5 (downCost.drop 12) 2 29839930 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan hit5 (downCost.drop 11) 3 41364219 0 = false := by
  change scan hit5 (11524289 :: downCost.drop 12) 3 41364219 0 = false
  exact scan_reassemble hit5 11524289 (downCost.drop 12) 3 41364219 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan hit5 (downCost.drop 11) 2 30249674 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan hit5 (downCost.drop 10) 3 41364219 0 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 3 41364219 0 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 3 41364219 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan hit5 (downCost.drop 11) 2 30549193 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan hit5 (downCost.drop 11) 1 19434648 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan hit5 (downCost.drop 10) 2 30549193 10815026 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 30549193 10815026 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 30549193 10815026
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan hit5 (downCost.drop 9) 3 41364219 0 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 3 41364219 0 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 3 41364219 0
    (by decide) (by decide) down5Chunk16 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan hit5 (downCost.drop 11) 2 31040646 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan hit5 (downCost.drop 11) 1 19926101 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan hit5 (downCost.drop 10) 2 31040646 10323573 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 31040646 10323573 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 31040646 10323573
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan hit5 (downCost.drop 10) 1 20225620 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan hit5 (downCost.drop 9) 2 31040646 10323573 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 31040646 10323573 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 31040646 10323573
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan hit5 (downCost.drop 8) 3 41364219 0 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 3 41364219 0 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 3 41364219 0
    (by decide) (by decide) down5Chunk20 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan hit5 (downCost.drop 11) 2 31585982 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan hit5 (downCost.drop 11) 1 20471437 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan hit5 (downCost.drop 10) 2 31585982 9778237 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 31585982 9778237 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 31585982 9778237
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan hit5 (downCost.drop 10) 1 20770956 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan hit5 (downCost.drop 9) 2 31585982 9778237 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 31585982 9778237 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 31585982 9778237
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan hit5 (downCost.drop 9) 1 21262409 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan hit5 (downCost.drop 8) 2 31585982 9778237 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 31585982 9778237 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 31585982 9778237
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan hit5 (downCost.drop 7) 3 41364219 0 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 3 41364219 0 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 3 41364219 0
    (by decide) (by decide) down5Chunk26 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan hit5 (downCost.drop 11) 2 31780388 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan hit5 (downCost.drop 11) 1 20665843 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan hit5 (downCost.drop 10) 2 31780388 9583831 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 31780388 9583831 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 31780388 9583831
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan hit5 (downCost.drop 10) 1 20965362 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan hit5 (downCost.drop 9) 2 31780388 9583831 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 31780388 9583831 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 31780388 9583831
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan hit5 (downCost.drop 9) 1 21456815 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan hit5 (downCost.drop 8) 2 31780388 9583831 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 31780388 9583831 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 31780388 9583831
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan hit5 (downCost.drop 8) 1 22002151 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan hit5 (downCost.drop 7) 2 31780388 9583831 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 31780388 9583831 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 31780388 9583831
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan hit5 (downCost.drop 6) 3 41364219 0 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 3 41364219 0 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 3 41364219 0
    (by decide) (by decide) down5Chunk34 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan hit5 (downCost.drop 11) 2 32853639 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan hit5 (downCost.drop 11) 1 21739094 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan hit5 (downCost.drop 10) 2 32853639 8510580 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 32853639 8510580 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 32853639 8510580
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan hit5 (downCost.drop 10) 1 22038613 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan hit5 (downCost.drop 9) 2 32853639 8510580 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 32853639 8510580 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 32853639 8510580
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan hit5 (downCost.drop 9) 1 22530066 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan hit5 (downCost.drop 8) 2 32853639 8510580 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 32853639 8510580 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 32853639 8510580
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan hit5 (downCost.drop 8) 1 23075402 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan hit5 (downCost.drop 7) 2 32853639 8510580 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 32853639 8510580 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 32853639 8510580
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan hit5 (downCost.drop 7) 1 23269808 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan hit5 (downCost.drop 6) 2 32853639 8510580 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 32853639 8510580 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 32853639 8510580
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan hit5 (downCost.drop 5) 3 41364219 0 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 3 41364219 0 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 3 41364219 0
    (by decide) (by decide) down5Chunk44 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan hit5 (downCost.drop 11) 2 33089575 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan hit5 (downCost.drop 11) 1 21975030 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan hit5 (downCost.drop 10) 2 33089575 8274644 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 33089575 8274644 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 33089575 8274644
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan hit5 (downCost.drop 10) 1 22274549 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan hit5 (downCost.drop 9) 2 33089575 8274644 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 33089575 8274644 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 33089575 8274644
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan hit5 (downCost.drop 9) 1 22766002 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan hit5 (downCost.drop 8) 2 33089575 8274644 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 33089575 8274644 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 33089575 8274644
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan hit5 (downCost.drop 8) 1 23311338 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan hit5 (downCost.drop 7) 2 33089575 8274644 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 33089575 8274644 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 33089575 8274644
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan hit5 (downCost.drop 7) 1 23505744 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan hit5 (downCost.drop 6) 2 33089575 8274644 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 33089575 8274644 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 33089575 8274644
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan hit5 (downCost.drop 6) 1 24578995 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan hit5 (downCost.drop 5) 2 33089575 8274644 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 33089575 8274644 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 33089575 8274644
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan hit5 (downCost.drop 4) 3 41364219 0 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 3 41364219 0 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 3 41364219 0
    (by decide) (by decide) down5Chunk56 down5Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan hit5 (downCost.drop 11) 2 33583952 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan hit5 (downCost.drop 11) 1 22469407 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan hit5 (downCost.drop 10) 2 33583952 7780267 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 33583952 7780267 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 33583952 7780267
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan hit5 (downCost.drop 10) 1 22768926 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan hit5 (downCost.drop 9) 2 33583952 7780267 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 33583952 7780267 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 33583952 7780267
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan hit5 (downCost.drop 9) 1 23260379 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan hit5 (downCost.drop 8) 2 33583952 7780267 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 33583952 7780267 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 33583952 7780267
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan hit5 (downCost.drop 8) 1 23805715 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan hit5 (downCost.drop 7) 2 33583952 7780267 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 33583952 7780267 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 33583952 7780267
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan hit5 (downCost.drop 7) 1 24000121 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan hit5 (downCost.drop 6) 2 33583952 7780267 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 33583952 7780267 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 33583952 7780267
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan hit5 (downCost.drop 6) 1 25073372 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan hit5 (downCost.drop 5) 2 33583952 7780267 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 33583952 7780267 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 33583952 7780267
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan hit5 (downCost.drop 5) 1 25309308 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan hit5 (downCost.drop 4) 2 33583952 7780267 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 33583952 7780267 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 33583952 7780267
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan hit5 (downCost.drop 3) 3 41364219 0 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 3 41364219 0 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 3 41364219 0
    (by decide) (by decide) down5Chunk70 down5Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan hit5 (downCost.drop 11) 2 33842705 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan hit5 (downCost.drop 11) 1 22728160 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan hit5 (downCost.drop 10) 2 33842705 7521514 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 33842705 7521514 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 33842705 7521514
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan hit5 (downCost.drop 10) 1 23027679 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan hit5 (downCost.drop 9) 2 33842705 7521514 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 33842705 7521514 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 33842705 7521514
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan hit5 (downCost.drop 9) 1 23519132 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan hit5 (downCost.drop 8) 2 33842705 7521514 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 33842705 7521514 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 33842705 7521514
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan hit5 (downCost.drop 8) 1 24064468 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan hit5 (downCost.drop 7) 2 33842705 7521514 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 33842705 7521514 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 33842705 7521514
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan hit5 (downCost.drop 7) 1 24258874 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan hit5 (downCost.drop 6) 2 33842705 7521514 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 33842705 7521514 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 33842705 7521514
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan hit5 (downCost.drop 6) 1 25332125 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan hit5 (downCost.drop 5) 2 33842705 7521514 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 33842705 7521514 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 33842705 7521514
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan hit5 (downCost.drop 5) 1 25568061 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan hit5 (downCost.drop 4) 2 33842705 7521514 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 33842705 7521514 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 33842705 7521514
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan hit5 (downCost.drop 4) 1 26062438 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan hit5 (downCost.drop 3) 2 33842705 7521514 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 33842705 7521514 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 33842705 7521514
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan hit5 (downCost.drop 2) 3 41364219 0 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 3 41364219 0 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 3 41364219 0
    (by decide) (by decide) down5Chunk86 down5Chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan hit5 (downCost.drop 11) 2 35567206 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan hit5 (downCost.drop 11) 1 24452661 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan hit5 (downCost.drop 10) 2 35567206 5797013 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 35567206 5797013 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 35567206 5797013
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan hit5 (downCost.drop 10) 1 24752180 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan hit5 (downCost.drop 9) 2 35567206 5797013 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 35567206 5797013 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 35567206 5797013
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan hit5 (downCost.drop 9) 1 25243633 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan hit5 (downCost.drop 8) 2 35567206 5797013 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 35567206 5797013 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 35567206 5797013
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan hit5 (downCost.drop 8) 1 25788969 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan hit5 (downCost.drop 7) 2 35567206 5797013 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 35567206 5797013 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 35567206 5797013
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan hit5 (downCost.drop 7) 1 25983375 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan hit5 (downCost.drop 6) 2 35567206 5797013 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 35567206 5797013 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 35567206 5797013
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan hit5 (downCost.drop 6) 1 27056626 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan hit5 (downCost.drop 5) 2 35567206 5797013 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 35567206 5797013 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 35567206 5797013
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan hit5 (downCost.drop 5) 1 27292562 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan hit5 (downCost.drop 4) 2 35567206 5797013 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 35567206 5797013 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 35567206 5797013
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan hit5 (downCost.drop 4) 1 27786939 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan hit5 (downCost.drop 3) 2 35567206 5797013 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 35567206 5797013 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 35567206 5797013
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan hit5 (downCost.drop 3) 1 28045692 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan hit5 (downCost.drop 2) 2 35567206 5797013 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 2 35567206 5797013 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 2 35567206 5797013
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan hit5 (downCost.drop 1) 3 41364219 0 = false := by
  change scan hit5 (5797013 :: downCost.drop 2) 3 41364219 0 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 2) 3 41364219 0
    (by decide) (by decide) down5Chunk104 down5Chunk123

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan hit5 (downCost.drop 11) 2 37612431 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan hit5 (downCost.drop 11) 1 26497886 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan hit5 (downCost.drop 10) 2 37612431 3751788 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 37612431 3751788 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 37612431 3751788
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan hit5 (downCost.drop 10) 1 26797405 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan hit5 (downCost.drop 9) 2 37612431 3751788 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 37612431 3751788 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 37612431 3751788
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan hit5 (downCost.drop 9) 1 27288858 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan hit5 (downCost.drop 8) 2 37612431 3751788 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 37612431 3751788 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 37612431 3751788
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan hit5 (downCost.drop 8) 1 27834194 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan hit5 (downCost.drop 7) 2 37612431 3751788 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 37612431 3751788 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 37612431 3751788
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan hit5 (downCost.drop 7) 1 28028600 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan hit5 (downCost.drop 6) 2 37612431 3751788 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 37612431 3751788 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 37612431 3751788
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan hit5 (downCost.drop 6) 1 29101851 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan hit5 (downCost.drop 5) 2 37612431 3751788 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 37612431 3751788 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 37612431 3751788
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan hit5 (downCost.drop 5) 1 29337787 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan hit5 (downCost.drop 4) 2 37612431 3751788 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 37612431 3751788 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 37612431 3751788
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan hit5 (downCost.drop 4) 1 29832164 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan hit5 (downCost.drop 3) 2 37612431 3751788 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 37612431 3751788 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 37612431 3751788
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan hit5 (downCost.drop 3) 1 30090917 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan hit5 (downCost.drop 2) 2 37612431 3751788 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 2 37612431 3751788 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 2 37612431 3751788
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan hit5 (downCost.drop 2) 1 31815418 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan hit5 (downCost.drop 1) 2 37612431 3751788 = false := by
  change scan hit5 (5797013 :: downCost.drop 2) 2 37612431 3751788 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 2) 2 37612431 3751788
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan hit5 (downCost.drop 0) 3 41364219 0 = false := by
  change scan hit5 (3751788 :: downCost.drop 1) 3 41364219 0 = false
  exact scan_reassemble hit5 3751788 (downCost.drop 1) 3 41364219 0
    (by decide) (by decide) down5Chunk124 down5Chunk145

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 144889093 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 144889093 70025173 3 5 17070315 28660954 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := SparseExchangePoints.answer
