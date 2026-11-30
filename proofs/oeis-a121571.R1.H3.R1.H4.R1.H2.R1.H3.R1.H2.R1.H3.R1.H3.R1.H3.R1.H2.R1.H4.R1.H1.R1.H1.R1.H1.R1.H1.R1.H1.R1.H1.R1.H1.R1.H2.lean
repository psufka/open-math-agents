import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

private def hit4Block0 (q : ℕ) : Bool := packedDemand 0x288e4425117e00a22aba9444dfb2889a865109208a2096d14410542881d4e5103434a20558943f8a12877bba50e8d04a1c49a1437d96286c5f450d4420a1a5471432e37286284c50c4050a18121942ed19285d87a50ba084a16941142cd4b28587d450b0e74a15878942adb8285561650a98f8a13c5c9426550284c43a509419ca120801423e2a284482450882e8a10e4c14219f32840ccc507fe38a0ff1e941f289 q 6 0 48
private def hit4Block1 (q : ℕ) : Bool := packedDemand 0x28e445e51c8004a38a589470ab428e0fbc51c14e4a37a02146e3a728dc59651b7abca36e05146768728cc91c5197cf0a31a5c1462d5e28c30c25185d20a3078b945fe5028be22851795d8a2eba1945d30328b7f54516ea5ca2d937145989d28b1348515fa14a2bed494559dd28a3e5a51472e0a28e44145057d289f7365135238a267cb144ca412899038512ddfca2599f944b22628908f05120e48a23a84144747d q 6 0 48
private def hit4Block2 (q : ℕ) : Bool := packedDemand 0x294a166528dde4a5083614a0155293e8965279738a4df12949b4b72935d3e525ca50a4ae141494eb8292970e5251f80a4a347949347f29263b45245148a488091490b24291e150523ae44a4720b948c26d29181f652293f4a450471489c982910cd852213b0a441e39487f28290d42a521a2bca4167694806e228f692e51ed1aca3d798147870d28ef54a51d7a9ca3aae89473f9f28e76d851ce928a39bbb1472ffc q 6 0 48
private def hit4Block3 (q : ℕ) : Bool := packedDemand 0x29a9af6534c490a6801894cef2a2997b54532cf78a655b694ca72d29944ce531ee98a629b714c43ed298822e530ef08a611d394c1f8529839c052fd39ca5dedc14bbb13297564a52e726ca5be8414b7be8296eb1c52db7c4a5b49e14b689c296bf3052d54b4a5a84094b464b29681e652cfb44a5988214b2ed629633b252c21b8a57d5514aee4c295a8f652aaec4a54cad14a92e0294f584529d4d0a52c3314a55ca q 6 0 48
private def hit4Block4 (q : ℕ) : Bool := packedDemand 0x2a064a0540c12ca80da71501a352a0240854003a0a7fa0094feba129fa5b453ef610a7db5014fb55b29f4d4a53e4a58a7c8d414f8c9129ede4253d7d58a7a6f594f3cd929e4bd853c931ca773a314ecb0929d6c8c53a1d94a7431914e77f529ca1d053940c0a720b314e259829c466e5387fd4a70c8014e0ffa29c08f6537ee38a6eeb714ddc8829b4c7253698b8a6ce5214d8c2129afaae535c084a6b32614d52e2 q 6 0 48
private def hit4Block5 (q : ℕ) : Bool := packedDemand 0x2a7ee3854fb9eca9f5eb153e7212a7a44854f3b00a9d8a8153ada32a6faaa54dab44a9af8a9531ca62a61c2254bcebca97382152de002a5726a54a8deca94fc29529a302a51aea54a0854a93e601526cbe2a4c44854948a4a9196015219f12a3f3105479d2ca8efb1151c3142a38616546a2bca8d452951935e2a2e1c254562f8a899749511a7d2a22f3c543dbc4a872dc150e4962a0d56854188a4a81bd2950327c q 6 0 48
private def hit4Block6 (q : ℕ) : Bool := packedDemand 0x2ae08dc55be6c4ab6d74156d14b2ad924455b025cab572d156aa1a2ad454055a4a94ab48751566d662acb24e559596cab14bd155e92b2abbbb25567e20aacf99955787b2aad712555a32caab1dc155581a2aa837c554c70caa92891551cc62aa16b65537fc4aa673a154cbcf2a98b5255310dcaa574f154a4bc2a943cc5527238aa4cf49547daf2a8f0425518508aa2c5b95453a02a88e84550a428aa0df115404a7 q 6 0 48
private def hit4Block7 (q : ℕ) : Bool := packedDemand 0x2b5cf0656b8024ad5afd15aa4e82b4f624569ddb4ad329815a60f02b43caa5683ff4aceae3959d3a52b38754566e634accac1959920a2b31efc565890cacacef15957c02b24f6856468c0ac729c158d8302b17c56562ebc4ac5c99958b3e12b1123e561f4f4ac342015856172b088a6560d214ac12b71581bed2b01e785602c24ac053b15807682afe39855f816cabd4931579f912af0b2c55e0110abaae79572c17 q 6 0 48
private def hit4Block8 (q : ℕ) : Bool := packedDemand 0x2bb98b057728ccaedf6395dba382bb687a57660f0aebeca95d771f2baed28575b6f8aeb0cb95d50122ba9eb45748bc4ae885f15d10b42ba1e485742fc4ae7d5c15cf69c2b9b1e0571feb4ae328895c4ca52b86b5a570c138ae179a95c163d2b7de6056fa8e0ade96195bc6122b78c0256f16d0add5c915b964b2b6d99e56da3dcadb21a15b40412b66e3456ca00cad916895b1eaf2b63ad456c3ad0ad838b15af4a0 q 6 0 48
private def hit4Block9 (q : ℕ) : Bool := packedDemand 0x2c25e085841d08b0686d160c39e2c1628e582a734b052c69608d212c0e0a658170b8b02ca416036832c067bc580b19cb0110c1601be72c03284580332cb004fa95fe5be2bfc18c57ebd44afd11015f7c8a2becd4a57d12acaf9b6795f27ff2be32be57bdc30af716f15ed2e02bd8e4857b0704af5c3d95eb4852bd356857a419caf404e15e5bbe2bc4ed45788510af0f6795e07942bbf4125778a78aeea6695dd1ad q 6 0 48
private def hit4Block10 (q : ℕ) : Bool := packedDemand 0x2c8fbfe591a074b2218516430ed2c85d645908508b20df816412ea2c7e0c658f63b8b1eb49163be262c773cc58e53dcb1bbc3963774b2c6e63058dbc88b176d2962bdde2c56d9c58a798cb1439096278972c4b2085894628b11bb916236962c46262588a16cb10b3496212292c41bec5883350b0fa5c961d5a52c3aaea5871a38b0e189161be6a2c3691058635ecb0c44196185de2c2d858585ac4cb0b43716131c6 q 6 0 48
private def hit4Block11 (q : ℕ) : Bool := packedDemand 0x2d0bd565a15464b4280116826de2d04ad85a025b8b3f4ae967cd202cf836859ed2d0b3bd0616770ab2cea5fe59d491cb389d096712112ce1dbc59bf694b35d211669ebb2ccee24599bc94b336d21664f922cc903059901ecb31de3166333b2cc64445980e38b30066965eac72cbb5f059723fcb2d4ca965a47e2cadf785955614b2a1971653dd92ca7968594abc0b292df165219c2ca14065938bd8b25fe79648129 q 6 0 48
private def hit4Block12 (q : ℕ) : Bool := packedDemand 0x2d7c02e5af6188b5e4bd96bb7752d750bc5ae80ccb5c83416b8b702d707ec5ae0544b59a5996b0a2f2d5c2f25ab7090b5634596ac4092d568f65aaaaf0b552b216a95752d5201c5aa24a8b53c9796a64322d4be365a87250b50334169f8762d3eea25a7a844b4bfbb96974dd2d2d9965a562f0b49cde16934932d268ce5a47130b47e6d168d7052d1ab9a5a2eda0b45bb9168aff82d158a25a252b4b43c619687400 q 6 0 48
private def hit4Block13 (q : ℕ) : Bool := packedDemand 0x2df2d825be52f0b7ba3816f58722de7f425bcec08b790fa96f19cc2de162c5bb4b78b750a516e802d2dc7ab65b8cf68b718cf96e27292dc3dba5b7bcc0b6f5eb16ddbdb2dba1165b7044cb6cf5296d97e42db177e5b5e8e0b6bb0296d720f2dac6b25b57ffcb6959096cf0922d9dbda5b3a4e0b66a1d96cd3222d9a0fa5b33048b6657896cb9d52d963d85b25654b63dc216c6e482d8a8ee5b0ad20b6036c16bf5c6 q 6 0 48
private def hit4Block14 (q : ℕ) : Bool := packedDemand 0x2e6b7525cd2e48b9945097312142e5c38c5cb67c8b96c5d172b2e52e52f345c9eec0b93b7697258202e453965c8a164b9123b17211072e418b65c7fa84b8fd55971eab02e3ab665c6de84b8d1ea97184bc2e301c85c54b58b89ff8171369c2e2621c5c49e14b88bc517111a42e21a405c43234b85e97970a4c32e143505c1c848b8258297036422dfdb685bf7794b7ee7f96fcbec2df8dfc5bf1a68b7cff896f96ed q 6 0 48
private def hit4Block15 (q : ℕ) : Bool := packedDemand 0x2ee3e5e5dbcdfcbb7463976e4b52ed83745daf308bb27381763f592ec4a105d86cc0bb096597609c52ebf1665d7d56cbaf89c975e13e2eb8e545d68c80baa75e1754d9c2ea62985d3f500ba6f88974d4da2e99ff45d320a4ba56d4974a8512e94c5e5d26188ba4b1a1748c172e8c4105d0e4c4ba15251742a1a2e83f025d024b4b9fd1f173ecba2e7c4405cf4894b9de94173b8112e71af65cde610b9b3a39736307 q 6 0 48
private def hit4Block16 (q : ℕ) : Bool := packedDemand 0x2f5b8fe5eb5ef0bd645297ac0812f54f605ea6e2cbd454d17a81db2f4e64a5e9b4a8bd25fa17a392f2f467ba5e82564bcedef179c9a12f34ad45e66768bcccd71798f382f3160a5e56d7cbc9c4d1791dfe2f21c065e41648bc7cfa178f3ce2f1dd345e3572cbc635a178a4372f0fd425e191fcbc24d4978491e2f080905e0d084bc150b178229c2f043c85df86b8bbef3d977d6572ef40e05de63d8bbb7739775dd5 q 6 0 48
private def hit4Block17 (q : ℕ) : Bool := packedDemand 0x2fd85da5fab698bf548e17e90b02fd18e05f99e04bf1f6597e2d072fc42b65f83068bef28697dc02f2fb20d05f60d00beb51a17d5e7a2fa9cfe5f4c324be95c717d15012fa12405f3b32cbe72aa17ce4b32f9b60a5f348bcbe53ff97c970e2f90e245f1e678be3a9797c60052f8b61a5f161a0be1f5b17c018e2f7fb305ef83b0bdcde597b87a92f6f55c5ed570cbda9d097b42dd2f673125eca9c8bd8d3b97b100d q 6 0 48
private def hit4Block18 (q : ℕ) : Bool := packedDemand 0x305d85060bac3cc16dfc182818e304992c6090cd4c112c498224d1303c9366078f74c0f0b4181c2f03038096606f5d4c0cdf1981993e3031998605eb68c0b8ea1817145302c184604e858c093c1981221c301a6ae602f544c03e0f98077083009bc86010918c0140798015b830020c66003cf8bffc2417ff4262ffa9885fe4964bfb89e17f6fbb2fea3525fd4224bfa51797f34392fdc2905fb2c58bf637197ec43e q 6 0 48
private def hit4Block19 (q : ℕ) : Bool := packedDemand 0x30ddf7061b77c8c36a8e186aaec30d13fe619e070c339a798662f230cc42c61977e8c2f954985d53930b6806616bab8c2cbd6185969330afb36615c17cc2b3ff985653e30aad1c614b57cc2870318508ef30997246128928c24f3c184860d308f542611d848c223b39843f553086d946103118c2038e983decb3079ec860f3238c1db49183a8573074ef660e4894c1c6f91837b46306cc9260d1a28c1843f982f968 q 6 0 48
private def hit4Block20 (q : ℕ) : Bool := packedDemand 0x315d98e62baa30c573f398ad7ca315807c62a6490c5286898a4207314664a628bbc8c5162698a2afc31431d862848acc4fa3f989dda0313aa2a6269b68c4d2b4189896a312e852625ab64c4a7411894d1c311c86a623380cc4518a988990431131b06224e74c44134188712f310c29662106e0c41d1f18824483103fb26206f8cc3f6d0187c31c30f80ee61eef08c3d36298748fb30e7ee461cced8c38d3d1871808 q 6 0 48
private def hit4Block21 (q : ℕ) : Bool := packedDemand 0x31e21e663c2f70c785dd98ee35531dc28c63b7a84c7529b98ea41231ce11c6393038c71ce898e359131bc93c6373decc6d5a218daa6831b309663525dcc6957f98d285a31a4b086342db0c681f918d014d319f8aa633dc00c66f7298c96d23191f246315d18c626d498c2ab83184ac06302498c5f21718bdf17317a57262e7b40c5c7dc98b7dc7316ee9a62dd0c8c5ad1b98b3d0331679a662ca9c0c58df318af4d9 q 6 0 48
private def hit4Block22 (q : ℕ) : Bool := packedDemand 0x3273b4464e315cc9c1f91936dc6326a2de64d44acc96efa992cbb83254f0264a6fc4c94de29928d1c324e5f464990e0c91e95991fc0b323b6bc6471824c8c4739916696322c27c6453c84c8a12f9911d6732238246446bd4c876dd190e555321c12464361b8c859959909b0d3211624641d854c8387f1902146320292c63ec66cc7d3b218f9ab331f25be63daf48c7b57618f682b31ea44a63d421cc7a0b818f349d q 6 0 48
private def hit4Block23 (q : ℕ) : Bool := packedDemand 0x32ff79465f9e2ccbf1af997d36432f91f465efd54cbd6c7997a4b932f258e65e3a1ccbb4cc1973ac832e09c265b0918cb493f9965a3332ca5366594258cb27fb1964d3832c5b4a658a134cb13159960c1332bab4c656cb84cad523195aa1632b261665624a4cabfd09957a3a32ac4386557490caa2d79953fb4329f26a6538c0cca227a19443823285bd26506f64ca0592193f088327c11a64f6070c9d4e3993a855 q 6 0 48
private def hit4Block24 (q : ℕ) : Bool := packedDemand 0x33954dc6724024ce47ff99c48a1338152c67025d8cdfdbf99bed26337bc1e66f2fc0cdc5ea19b7d2b336c41266d4838cda2ae99b454c33640dc66bb068cd742119ae5f4335c6fe66b141ccd5d1a19aa74e3353bf466a3b8ccd46ff99a7ee8334f204669cfaccd24aa99a46b0334848a668f0b4cd121999a0c21333c8f666755b8ccdfb41999da0332fc6c6651174cc89fd1991155331e7ca662e9eccc1e5f1983a3c q 6 0 48
private def hit4Block25 (q : ℕ) : Bool := packedDemand 0x3427b6a6841f38d0802a1a0efb73418a666829f0cd043469a06144340a04a6812c48d0236f9a042e93406f90680a460cff04819fdb7933f6b9c67ec954cfd68199f8c1633f051c67dd350cfb28499f601133eb12e67d2270cf82c199efc2233dbcec67ad868cf586299e9d8833d34aa67a62a8cf448e19e793833ca4566776c24cee5f919dbeb233b411e6755060cea4bf19cfb33339c1c467345ecce675299cb135 q 6 0 48
private def hit4Block26 (q : ℕ) : Bool := packedDemand 0x34b8ec6696fd44d2d52a1a5801834ab2ba6953228d2a4251a5277734a46b669416bcd273229a4d4d034941ce6924740d23e049a47964348b7e8690fc68d1f6519a3c255347411a68e6cecd1b5c71a363d934685d868ccf54d198849a31bdf346360668c5b9cd18a211a30cc8345eda468bda58d179319a2dfb73454efe689b3c0d1284c9a24f80343cc986870908d0d83e1a1a7a63432b6868611fcd0aa601a145d9 q 6 0 48
private def hit4Block27 (q : ℕ) : Bool := packedDemand 0x354495e6a88c44d501321a9efd1353c6fa6a7851cd4ef331a9ba3a3536a846a65f48d4bbe09a9769c35286306a2cec8d43e129a85518350914c6a0dad0d4168f9a7f80e34fe69669f8d74d3eefb1a7cedf34f4c5269e8350d3c45c9a7792b34ea42269ccffcd390199a6e53a34dc7d269b4648d3658c1a6ad6c34d5ab669a3808d32a149a64b8e34c731a698b458d307ae9a6060934bfcd8697e45cd2f7381a5e0fc q 6 0 48
private def hit4Block28 (q : ℕ) : Bool := packedDemand 0x36079be6c0beb8d812071afb58d35eb8946bd52c8d795321af160c35daf7a6bad3e0d73f7b1ae7c5135ce0586b97b84d723e31adfb4c35baca86b753fcd6d83f9ad9e4235adcf66b4db08d68ef81ad0fb5359c5486b368ccd656f41acaa6c358dfba6b1aa20d62db89ac5386358a4da6b0e480d611ec9abaaf83572f1c6add444d5b6cb9ab5d9c356913e6ad0e20d581a09aac820354c8626a98d54d5289c1aa3ab5 q 6 0 48
private def hit4Block29 (q : ℕ) : Bool := packedDemand 0x36ac1126d52e30daa33a9b50eb7369bd566d281e0da2ed31b454253688ee86d08a14d9f21a1b3e3df3677a4e6cee0bcd9d4b29b34b6c36626406cc38e0d986631b308e3365e1906cb9a48d9709d1b2b5e93654bdc6ca6e10d919939b2161136426d86c7d7f0d8ebb59b1a3c136343386c553f8d891901b0fde1361d04e6c39b58d869109b0c16c36160b26c29b40d84cbd1b096d536121de6c20760d830a11b0522b q 6 0 48
private def hit4Block30 (q : ℕ) : Bool := packedDemand 0x376de0e6ed465cdd8ece1bac459375537a6ea4fd8dd426f9ba55183748fe06e8ff30dd06829ba026b373e4e06e62290dcb1ad9b94bc237291ec6e523b0dc9cef9b924b5371c54e6e2df94dc426e9b8731937095666dff8e4dbebf61b7b36c36f425e6de71b0dbb01d9b737d536dff3a6db7480db67049b6bfb036cbcbc6d95a34db27da9b5fd4a36b94846d6fa90dadc3f1b59a7b36b2f226d64858dac65f1b57084 q 6 0 48
private def hit4Block31 (q : ℕ) : Bool := packedDemand 0x37f8b6a6febefcdfd7c19bfab5037f4eb46fdcdc4dfa5f71bf11a437e22e86fbc21cdf64bd1bebf2d37cf65e6f9a5a4df30499be4ea137c94c26f895c8df01c99bdfec637bdb1a6f79b30debf101bd7b7b37abc166f4fde8de91919bd0bd037a12246f38814de5c6b1bc6c16378cbe06f15c24de22819bc35ec3784e946f077d8de0c7f1bc16593781dbe6f00624ddff721bbf8e9377e8f46ef6960dde1209bb97bd q 6 0 48
private def hit4Block32 (q : ℕ) : Bool := packedDemand 0x3892dc67123310e243e61c45fb3388956c7101560e1f6761c366483869d5e70d2f64e19e661c327a23864d8c70c24f8e1823d9c2e594385909470b1754e15bac9c2b5e73854eba70a67a4e143e51c28050384f166709cd78e12da19c2452f3836f887069070e0b1941c1608c382957a704eb08e099289c126b3382182e7040a28e07fd01c0fa25381c01a703624ce0687b1c07b42380b2f470150a0e029511bfcd2f q 6 0 48
private def hit4Block33 (q : ℕ) : Bool := packedDemand 0x393df5e7274070e4e4511c9b2703935c7a726a91ce4cdc89c98782392cdaa7258d64e4aa211c94edb3924c4a72422d4e466eb1c8a8de3914f127218e00e40c119c801b338fe0f471f8258e3dcc49c7810d38efcd071d83e0e3a1339c7261038de74471b7670e34e351c699c538d2ea6719a860e31c6c9c630ae38c5f127184730e2d7ff9c571f438ad93e7157620e2aa421c535df38a47847139224e259e89c4b0fb q 6 0 48
private def hit4Block34 (q : ℕ) : Bool := packedDemand 0x39feac073f16cce7b03a9cf51cc39e4d5e73c67f8e7605d9ceb6be39d67d073a3ec4e7476a9ce8ab939cc540739368ce70efb1cdefd939bc1847377034e6edb69cdc35239b72387357ef4e6a7e11cd3ac5399d13673397d8e6659b9ccaa4a399067a731d92ce63a131cc15373981dba72f8d44e5e8359cbcef9397756272ea014e5d2559cb63793966a7c72c5f38e587b49caf698395b3047295c54e513b41ca273c q 6 0 48
private def hit4Block35 (q : ℕ) : Bool := packedDemand 0x3aa7056754b018ea94b09d512563aa0740753fbb0ea6e379d4d4f53a989f4751b164ea2d0e1d435e53a8370074f2e3ce9cb069d38a6f3a70dec74da708e9abb39d3572f3a6914a74c8660e98ba59d2d0c33a554ec749de44e9377b1d24dd93a4960674916ace914b89d226cc3a432ec748297ce9023c9d201d43a3fec4747489ce8d7d51d197983a210647438224e867ea1d09ccc3a0da0a7418948e8264c1d03276 q 6 0 48
private def hit4Block36 (q : ℕ) : Bool := packedDemand 0x3b78fd876ea5d0edcd429db82673b6f59476dd5d4edaead1db4dcc3b64d6476ae76ced4fdc9da820d3b4ca7e7698a8ced14651da0e2e3b3f0ce7672280ecaa5c9d9212b3b239d676380dcec67a31d8c7cc3b16fa2762c758ec56b39d893453b1214076142a8ec27029d7de5a3aefa8c75d8aa8eba9579d73ea03ae7b6475ce1e8eb8bc69d70e053ae01ba75bc200eb75c41d6e8e33ac83227589084eaeed11d5d1e6 q 6 0 48
private def hit4Block37 (q : ℕ) : Bool := packedDemand 0x3c355ea786a680f0b2cb9e140b93c207947819becf0223f1e03f293c04e1c7801e70effadc9dfe08f3bfbf6677edc4cefcf409df7ec23bed85e77cc680ef8a181ded7e23bd7eec7797424ef1c691dddfa03bbae0a7771410eedaf41ddb3123bb31f47763b6ceec4f19dd6c733bab4a87752cf4ee85c79dc7a7e3b8e0827714318ee26f81dc48983b858bc770a6e4ee0ea39dc0d4c3b809b676f5450ede5489dbca61 q 6 0 48
private def hit4Block38 (q : ℕ) : Bool := packedDemand 0x3cfc51a79f1fc4f3dc6a9e7b5ff3cf5f0a79e4720f3c6681e6e7c13cdc5b279b7610f362b49e6b5db3ccc90a7998cd0f303e41e5cd4e3cb58c27961550f2bc311e5763d3ca533e7934440f25e641e4a9673c94d847928a98f2427d1e46e1b3c8cb20790dd54f21af19e419e53c7f6a878fe2bcf1ef7e9e3db3f3c6a56478bc718f171921e2cab93c5757c78acc80f1582a1e28c133c4d1d87894e5cf128791e1ec3b q 6 0 48
private def hit4Block39 (q : ℕ) : Bool := packedDemand 0x3dbfc827b7d088f6e3889ed559f3daa8947b497c8f68ec69eccda63d8d7b27b165f8f60cb11ebdf9c3d7b5787aeb234f5bcd41eb6fab3d6913c7ad1f08f5a1d31eb34dc3d63e447ac6e34f5863b1eb06903d5a87c7ab1fa8f54cd79ea7c3f3d3c6f87a78a80f4cf719e981af3d2de387a58248f49cc29e9348d3d25e707a4b44cf48b8e9e8c7ca3d184c67a2cd30f439cf1e85d983d0648e7a08930f40e331e80d4f q 6 0 48
private def hit4Block40 (q : ℕ) : Bool := packedDemand 0x3ec1b4c7d75760fabe4a9f54aaf3ea931a7d4df24fa87b19f506f23e9ae567d27270fa4ba39f47f2c3e7ef1a7ce8740f9cd2b1f38a5b3e708c07cdffc4f998001f2fa7e3e5956e7ca20b8f930429f24fd03e46a687c894e4f9081e1f1e24e3e3a6ce7c72d0cf8d9391f1955c3e2fbce7c4506cf870389f0435c3e0816e7c04070f8055a9efd62a3dfa2ec7bd8d8cf7b05f1eedfb93dda7fa7baeb04f7344b9ee1b2f q 6 0 48
private def hit4Block41 (q : ℕ) : Bool := packedDemand 0x3fb05bc7f4edd8fe7eb59fcfac63f9bff67f37558fe5f629fc70003f870427ef94ecfdeb2a1fbb5373f7219e7ee38a8fdc06a1fb39853f62e107eb210cfd591e9fa710b3f485a07e84d04fd02151f909b33f1c54c7e318e4fc5ed71f8b92a3f11c027e21670fc406c9f86b843f0b8da7e0cedcfc0b239f7c18d3eeb14c7dd0b2cfb903d1f6e1b73ed8e367dadc80fb4e759f67ee83ecf7fc7d971acfb2a789f64d54 q 6 0 48
private def hit4Block42 (q : ℕ) : Bool := packedDemand 0x4084272810303d02038ba03ca01407378c80e695101bf2b202e593405816a80a22250141e320247954046d48808c53d0117952021f2f40432688078a3100e23d201b563402eb6a8057ebd00adc9a013de74026e1e804918d008f3ea010f66401c94880328210058ce2009fd84012858801fbad002bef1ffa39a3fed81a7fd31e8ffa2801ff09df3fdd8de7fb2ce4ff129e1fdfa7a3fb88a07f692f4fecea19fd8d48 q 6 0 48
private def hit4Block43 (q : ℕ) : Bool := packedDemand 0x41918e4832298d0633f320c3217418335682d8a710593a820b1253415c54c82b5071055a44a0aad0f4152e32829fff904d921a09a6874131a96825bbe904a3f6a090ccc411cc408234e350449d4a08657a41050528209b5103ec07a07a03040f01ae81cf98d038ea3207005840dec7281bafb1033976a064c3240c5012818693102f70ba05d91a40af6a0815b0e5026e69a04b52a408e3848112ad50222dea04331c q 6 0 48
private def hit4Block44 (q : ℕ) : Bool := packedDemand 0x42ae42e85455690a6b84a14affc42905d6850ee7109fddc213dc3d427b2ce84ed4c109c81c21353634262ab084c1905097468a129696423e16c8476bf108e428211c4f64236882846669508c80c21189aa423078884545c9088b71a10e030420b57a8413c7d0822712101d39420382e83dbc99077710a0ede2641d9252839d16906e68420d9eb341b3a82836657906c0a1a0d5ab8419f3488330e89065d0820cb4d8 q 6 0 48
private def hit4Block45 (q : ℕ) : Bool := packedDemand 0x43b703a8757bad0eac62a1d565043a6fb0874d4cd0e8865a1d0e2643a125c8740f650e80da21cf1b9439d77c87120fd0e191ca1bf107437859886edcb90dce4921b8426436935886976a90d2b1821a46354347796868e4990d0f82219dc694336766866590d0cbbd9218f10e4311e82861b8910c238ba18371c430443e85fc9c90be7faa17cd5042e4ea685bf2450b5e8ba16b7c542d1ebe85a35410b0e4c215c0dc q 6 0 48
private def hit4Block46 (q : ℕ) : Bool := packedDemand 0x44f193489c128513761aa265f7444cb99e898d49912e2dca258c7a44b0e268954a2112708b224dfc1448b23a88fdd4111eb19a23b6a04475e4c88e64c111bd4fa2338044451ec4889c4451125022222526443eabe887a0dd10e97122195c0442dc2e884a901109475a20fa93441d812883689910627e220c00444105dc87dd4110fa22621f417643e3a7e87c611d0f5875a1e7d6743cdca087943810eff52a1deffc q 6 0 48
private def hit4Block47 (q : ℕ) : Bool := packedDemand 0x464f3928c73c6d187a44a30ef22460dc3a8c12495182250a2fbf2e45f1ece8bd55d517715722e429745c74188b8297d16f3f122dd92045bb1968b6c84d16840622cfdcf459ac4c8b26b69164927a2c62a245850268ae62b51596a3a2aeef6455ba268ab1fa5156386a2ac2f145517828aa176d152b1722a538945431f48a84e9514fdc52291e2e45158bc8a1c4f51435f422853cd44fe5d289f80f513e617227cb40 q 6 0 48
private def hit4Block48 (q : ℕ) : Bool := packedDemand 0x47bc3b08f50e6d1e8e4723cbac1478f96c8f1a1291dd65823b55784764e7a8ebddd91d388523a478e4741e7a8e7b8811ce389a39c21b473554c8e692ad1cc1baa394ff147281b48e1c06d1c2abfa3845844707a268e035311beddc23700bc46de4268db5fc51b4aab236610246c56008d870d91af9e8235810946a60688d223891a431ea3468cd4682d248cdc2c919a42623340ae46642368cc66851984d3232f4a9 q 6 0 48
private def hit4Block49 (q : ℕ) : Bool := packedDemand 0x495237092987c52529b3a4a2c5a493e2729252cf124864b248abaa491093a91f931523e82ca47575a48e895c91c31d923359ba45af9d48b332e91561952295152450cba489d708911161d21f886a43ca004878a1090ef63921d6c9a4343c7486362290c56f1217ed0a42ee13485658e90a7729212000241ae75481ea00902610d204758a405f0448061ce8ffb9311f545ea3e8bcf47d12548fa06c11f35dd23de32d q 6 0 48
private def hit4Block50 (q : ℕ) : Bool := packedDemand 0x4b6494e96c0dc52cfe44259d57b4b38b00966c20d2cb9d72595bb44b16b6e962d1892bb8dea574f404ae00f6958f1892afce3a55ca004a9815495266752a4a52a537b034a5aa4694ab2f52942c6251d3464a3893a9451e6d289f95251338c4a21ec69414e4d27ed0424fd28e49f852693eb65927ac63a4f2d1749d101093921d1270d6b24da80f49a98a693462a5262176a4c0e62498177a92fdb0125e389a4b98f6 q 6 0 48
private def hit4Block51 (q : ℕ) : Bool := packedDemand 0x4d8aae29b068953608da26be1ed4d74ebc9aab24934ffd0a6955aa4d189549a2beb533f599a674a8b4ce35bc99aa8993335c0265c5834cac92e9951411329ec52641dc64c7b0d098dda6d31aabf2632e714c6484898add3d31344526252844c42e709884549310756a61df004c348e298165c5301fa7a5ffcb44bd872e97a72292f4bc925ded9b4bbd08c97740ad2ea3cf25cd8104b95f5497203fd2de3c525b4217 q 6 0 48
private def hit4Block52 (q : ℕ) : Bool := packedDemand 0x50952eaa129081424602a839734507046ea0cf365419236a821d155037e96a05f2c1400bc727f703c4fedb2e9fb1e693f140427e00fb4f96b429edf2113daabba7b507f4f657f69ea9a213d448c27941664f273d89e4a7c53c6012a7880774f034509dfbd993bde2f27782344ee1eda9d852853a0416a7405884e58f2e9caca69394176a714d924e0e7a89bf21c1379f3ca6e8c334dbd8f29b5fd1d36864026c7d1a q 6 0 48
private def hit4Block53 (q : ℕ) : Bool := packedDemand 0x56463feac808e158666eaae0b7e559fd24ab22f2d55c87faaae40e554a61caa8f84554177c2a7ff4b54c52e2a938f89525e6aaa408915473a22a879f555091de2a0e12153ef7fea7b58094e683da9c2684535c1eaa6b05894d5cf42999a2452fc9d0a55e4494a1d90a9413f05259b1ca48b021485f3aa90118451e59c2a36688546c29228d275a5168cbca28440d446989288ca8751135b4a1d3e91435c472860e97 q 6 0 48
private def hit4Block54 (q : ℕ) : Bool := packedDemand 0x1838e232fd19595f7686ebc6c52974deae2e0606c5bf74deb76d3a16a7c2ead3ba6c5a499b2b26ddfd63ce7dac637d958b1bc4b0c0609607dfdac055fe57869d8ae8974d5b7c872b593ec q 6 0 22
private def hit4 (q : ℕ) : Bool := (if q < 27648252 then (if q < 23852486 then (if q < 22283431 then (if q < 21648842 then (if q < 21263485 then hit4Block0 q else (if q < 21442556 then hit4Block1 q else hit4Block2 q)) else (if q < 21844706 then hit4Block3 q else (if q < 22033020 then hit4Block4 q else hit4Block5 q))) else (if q < 22925741 then (if q < 22490135 then hit4Block6 q else (if q < 22738080 then hit4Block7 q else hit4Block8 q)) else (if q < 23363881 then (if q < 23146950 then hit4Block9 q else hit4Block10 q) else (if q < 23622656 then hit4Block11 q else hit4Block12 q)))) else (if q < 25630728 then (if q < 24600021 then (if q < 24090349 then hit4Block13 q else (if q < 24339207 then hit4Block14 q else hit4Block15 q)) else (if q < 25084990 then (if q < 24842253 then hit4Block16 q else hit4Block17 q) else (if q < 25360744 then hit4Block18 q else hit4Block19 q))) else (if q < 26454101 then (if q < 25883865 then hit4Block20 q else (if q < 26162333 then hit4Block21 q else hit4Block22 q)) else (if q < 27046197 then (if q < 26753596 then hit4Block23 q else hit4Block24 q) else (if q < 27346393 then hit4Block25 q else hit4Block26 q))))) else (if q < 32918868 then (if q < 30025532 then (if q < 28668036 then (if q < 27933365 then hit4Block27 q else (if q < 28332587 then hit4Block28 q else hit4Block29 q)) else (if q < 29347119 then (if q < 29071293 then hit4Block30 q else hit4Block31 q) else (if q < 29667579 then hit4Block32 q else hit4Block33 q))) else (if q < 31181409 then (if q < 30421622 then hit4Block34 q else (if q < 30790118 then hit4Block35 q else hit4Block36 q)) else (if q < 31984975 then (if q < 31583291 then hit4Block37 q else hit4Block38 q) else (if q < 32381743 then hit4Block39 q else hit4Block40 q)))) else (if q < 36893865 then (if q < 34387160 then (if q < 33393992 then hit4Block41 q else (if q < 33829660 then hit4Block42 q else hit4Block43 q)) else (if q < 35516412 then (if q < 34980060 then hit4Block44 q else hit4Block45 q) else (if q < 36162368 then hit4Block46 q else hit4Block47 q))) else (if q < 39535127 then (if q < 37610285 then hit4Block48 q else (if q < 38508790 then hit4Block49 q else hit4Block50 q)) else (if q < 42339991 then (if q < 40664346 then hit4Block51 q else hit4Block52 q) else (if q < 45454316 then hit4Block53 q else hit4Block54 q))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 143873082 21098794 hit4) (upCost.drop 0) 4 49942390 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan hit4 (downCost.drop 29) 3 50797638 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan hit4 (downCost.drop 29) 2 36825757 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan hit4 (downCost.drop 28) 3 50797638 0 = false := by
  change scan hit4 (13971881 :: downCost.drop 29) 3 50797638 0 = false
  exact scan_reassemble hit4 13971881 (downCost.drop 29) 3 50797638 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan hit4 (downCost.drop 28) 2 36847676 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan hit4 (downCost.drop 27) 3 50797638 0 = false := by
  change scan hit4 (13949962 :: downCost.drop 28) 3 50797638 0 = false
  exact scan_reassemble hit4 13949962 (downCost.drop 28) 3 50797638 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan hit4 (downCost.drop 27) 2 36860120 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan hit4 (downCost.drop 26) 3 50797638 0 = false := by
  change scan hit4 (13937518 :: downCost.drop 27) 3 50797638 0 = false
  exact scan_reassemble hit4 13937518 (downCost.drop 27) 3 50797638 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan hit4 (downCost.drop 26) 2 36904086 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan hit4 (downCost.drop 25) 3 50797638 0 = false := by
  change scan hit4 (13893552 :: downCost.drop 26) 3 50797638 0 = false
  exact scan_reassemble hit4 13893552 (downCost.drop 26) 3 50797638 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan hit4 (downCost.drop 25) 2 36939537 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan hit4 (downCost.drop 24) 3 50797638 0 = false := by
  change scan hit4 (13858101 :: downCost.drop 25) 3 50797638 0 = false
  exact scan_reassemble hit4 13858101 (downCost.drop 25) 3 50797638 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan hit4 (downCost.drop 24) 2 37003220 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan hit4 (downCost.drop 23) 3 50797638 0 = false := by
  change scan hit4 (13794418 :: downCost.drop 24) 3 50797638 0 = false
  exact scan_reassemble hit4 13794418 (downCost.drop 24) 3 50797638 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan hit4 (downCost.drop 23) 2 37110666 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan hit4 (downCost.drop 22) 3 50797638 0 = false := by
  change scan hit4 (13686972 :: downCost.drop 23) 3 50797638 0 = false
  exact scan_reassemble hit4 13686972 (downCost.drop 23) 3 50797638 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan hit4 (downCost.drop 22) 2 37175379 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan hit4 (downCost.drop 21) 3 50797638 0 = false := by
  change scan hit4 (13622259 :: downCost.drop 22) 3 50797638 0 = false
  exact scan_reassemble hit4 13622259 (downCost.drop 22) 3 50797638 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan hit4 (downCost.drop 21) 2 37210756 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan hit4 (downCost.drop 20) 3 50797638 0 = false := by
  change scan hit4 (13586882 :: downCost.drop 21) 3 50797638 0 = false
  exact scan_reassemble hit4 13586882 (downCost.drop 21) 3 50797638 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan hit4 (downCost.drop 20) 2 37287959 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan hit4 (downCost.drop 19) 3 50797638 0 = false := by
  change scan hit4 (13509679 :: downCost.drop 20) 3 50797638 0 = false
  exact scan_reassemble hit4 13509679 (downCost.drop 20) 3 50797638 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan hit4 (downCost.drop 19) 2 37329953 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan hit4 (downCost.drop 18) 3 50797638 0 = false := by
  change scan hit4 (13467685 :: downCost.drop 19) 3 50797638 0 = false
  exact scan_reassemble hit4 13467685 (downCost.drop 19) 3 50797638 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan hit4 (downCost.drop 18) 2 37421158 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan hit4 (downCost.drop 17) 3 50797638 0 = false := by
  change scan hit4 (13376480 :: downCost.drop 18) 3 50797638 0 = false
  exact scan_reassemble hit4 13376480 (downCost.drop 18) 3 50797638 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan hit4 (downCost.drop 17) 2 37825730 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan hit4 (downCost.drop 16) 3 50797638 0 = false := by
  change scan hit4 (12971908 :: downCost.drop 17) 3 50797638 0 = false
  exact scan_reassemble hit4 12971908 (downCost.drop 17) 3 50797638 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan hit4 (downCost.drop 16) 2 37968877 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan hit4 (downCost.drop 15) 3 50797638 0 = false := by
  change scan hit4 (12828761 :: downCost.drop 16) 3 50797638 0 = false
  exact scan_reassemble hit4 12828761 (downCost.drop 16) 3 50797638 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan hit4 (downCost.drop 15) 2 38209608 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan hit4 (downCost.drop 14) 3 50797638 0 = false := by
  change scan hit4 (12588030 :: downCost.drop 15) 3 50797638 0 = false
  exact scan_reassemble hit4 12588030 (downCost.drop 15) 3 50797638 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan hit4 (downCost.drop 14) 2 38297215 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan hit4 (downCost.drop 13) 3 50797638 0 = false := by
  change scan hit4 (12500423 :: downCost.drop 14) 3 50797638 0 = false
  exact scan_reassemble hit4 12500423 (downCost.drop 14) 3 50797638 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan hit4 (downCost.drop 13) 2 38795479 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan hit4 (downCost.drop 12) 3 50797638 0 = false := by
  change scan hit4 (12002159 :: downCost.drop 13) 3 50797638 0 = false
  exact scan_reassemble hit4 12002159 (downCost.drop 13) 3 50797638 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan hit4 (downCost.drop 12) 2 38907984 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan hit4 (downCost.drop 11) 3 50797638 0 = false := by
  change scan hit4 (11889654 :: downCost.drop 12) 3 50797638 0 = false
  exact scan_reassemble hit4 11889654 (downCost.drop 12) 3 50797638 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan hit4 (downCost.drop 11) 2 39273349 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan hit4 (downCost.drop 10) 3 50797638 0 = false := by
  change scan hit4 (11524289 :: downCost.drop 11) 3 50797638 0 = false
  exact scan_reassemble hit4 11524289 (downCost.drop 11) 3 50797638 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan hit4 (downCost.drop 10) 2 39683093 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan hit4 (downCost.drop 9) 3 50797638 0 = false := by
  change scan hit4 (11114545 :: downCost.drop 10) 3 50797638 0 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 10) 3 50797638 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan hit4 (downCost.drop 10) 2 39982612 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan hit4 (downCost.drop 10) 1 28868067 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan hit4 (downCost.drop 9) 2 39982612 10815026 = false := by
  change scan hit4 (11114545 :: downCost.drop 10) 2 39982612 10815026 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 10) 2 39982612 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan hit4 (downCost.drop 8) 3 50797638 0 = false := by
  change scan hit4 (10815026 :: downCost.drop 9) 3 50797638 0 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 9) 3 50797638 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan hit4 (downCost.drop 10) 2 40474065 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan hit4 (downCost.drop 10) 1 29359520 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan hit4 (downCost.drop 9) 2 40474065 10323573 = false := by
  change scan hit4 (11114545 :: downCost.drop 10) 2 40474065 10323573 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 10) 2 40474065 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan hit4 (downCost.drop 9) 1 29659039 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan hit4 (downCost.drop 8) 2 40474065 10323573 = false := by
  change scan hit4 (10815026 :: downCost.drop 9) 2 40474065 10323573 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 9) 2 40474065 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan hit4 (downCost.drop 7) 3 50797638 0 = false := by
  change scan hit4 (10323573 :: downCost.drop 8) 3 50797638 0 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 8) 3 50797638 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan hit4 (downCost.drop 10) 2 41019401 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan hit4 (downCost.drop 10) 1 29904856 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan hit4 (downCost.drop 9) 2 41019401 9778237 = false := by
  change scan hit4 (11114545 :: downCost.drop 10) 2 41019401 9778237 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 10) 2 41019401 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan hit4 (downCost.drop 9) 1 30204375 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan hit4 (downCost.drop 8) 2 41019401 9778237 = false := by
  change scan hit4 (10815026 :: downCost.drop 9) 2 41019401 9778237 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 9) 2 41019401 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan hit4 (downCost.drop 8) 1 30695828 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan hit4 (downCost.drop 7) 2 41019401 9778237 = false := by
  change scan hit4 (10323573 :: downCost.drop 8) 2 41019401 9778237 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 8) 2 41019401 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan hit4 (downCost.drop 6) 3 50797638 0 = false := by
  change scan hit4 (9778237 :: downCost.drop 7) 3 50797638 0 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 7) 3 50797638 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan hit4 (downCost.drop 10) 2 41213807 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan hit4 (downCost.drop 10) 1 30099262 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan hit4 (downCost.drop 9) 2 41213807 9583831 = false := by
  change scan hit4 (11114545 :: downCost.drop 10) 2 41213807 9583831 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 10) 2 41213807 9583831
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan hit4 (downCost.drop 9) 1 30398781 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan hit4 (downCost.drop 8) 2 41213807 9583831 = false := by
  change scan hit4 (10815026 :: downCost.drop 9) 2 41213807 9583831 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 9) 2 41213807 9583831
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan hit4 (downCost.drop 8) 1 30890234 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan hit4 (downCost.drop 7) 2 41213807 9583831 = false := by
  change scan hit4 (10323573 :: downCost.drop 8) 2 41213807 9583831 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 8) 2 41213807 9583831
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan hit4 (downCost.drop 7) 1 31435570 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan hit4 (downCost.drop 6) 2 41213807 9583831 = false := by
  change scan hit4 (9778237 :: downCost.drop 7) 2 41213807 9583831 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 7) 2 41213807 9583831
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan hit4 (downCost.drop 5) 3 50797638 0 = false := by
  change scan hit4 (9583831 :: downCost.drop 6) 3 50797638 0 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 6) 3 50797638 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan hit4 (downCost.drop 10) 2 42287058 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan hit4 (downCost.drop 10) 1 31172513 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan hit4 (downCost.drop 9) 2 42287058 8510580 = false := by
  change scan hit4 (11114545 :: downCost.drop 10) 2 42287058 8510580 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 10) 2 42287058 8510580
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan hit4 (downCost.drop 9) 1 31472032 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan hit4 (downCost.drop 8) 2 42287058 8510580 = false := by
  change scan hit4 (10815026 :: downCost.drop 9) 2 42287058 8510580 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 9) 2 42287058 8510580
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan hit4 (downCost.drop 8) 1 31963485 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan hit4 (downCost.drop 7) 2 42287058 8510580 = false := by
  change scan hit4 (10323573 :: downCost.drop 8) 2 42287058 8510580 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 8) 2 42287058 8510580
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan hit4 (downCost.drop 7) 1 32508821 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan hit4 (downCost.drop 6) 2 42287058 8510580 = false := by
  change scan hit4 (9778237 :: downCost.drop 7) 2 42287058 8510580 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 7) 2 42287058 8510580
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan hit4 (downCost.drop 6) 1 32703227 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan hit4 (downCost.drop 5) 2 42287058 8510580 = false := by
  change scan hit4 (9583831 :: downCost.drop 6) 2 42287058 8510580 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 6) 2 42287058 8510580
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan hit4 (downCost.drop 4) 3 50797638 0 = false := by
  change scan hit4 (8510580 :: downCost.drop 5) 3 50797638 0 = false
  exact scan_reassemble hit4 8510580 (downCost.drop 5) 3 50797638 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan hit4 (downCost.drop 10) 2 42522994 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan hit4 (downCost.drop 10) 1 31408449 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan hit4 (downCost.drop 9) 2 42522994 8274644 = false := by
  change scan hit4 (11114545 :: downCost.drop 10) 2 42522994 8274644 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 10) 2 42522994 8274644
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan hit4 (downCost.drop 9) 1 31707968 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan hit4 (downCost.drop 8) 2 42522994 8274644 = false := by
  change scan hit4 (10815026 :: downCost.drop 9) 2 42522994 8274644 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 9) 2 42522994 8274644
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan hit4 (downCost.drop 8) 1 32199421 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan hit4 (downCost.drop 7) 2 42522994 8274644 = false := by
  change scan hit4 (10323573 :: downCost.drop 8) 2 42522994 8274644 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 8) 2 42522994 8274644
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan hit4 (downCost.drop 7) 1 32744757 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan hit4 (downCost.drop 6) 2 42522994 8274644 = false := by
  change scan hit4 (9778237 :: downCost.drop 7) 2 42522994 8274644 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 7) 2 42522994 8274644
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan hit4 (downCost.drop 6) 1 32939163 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan hit4 (downCost.drop 5) 2 42522994 8274644 = false := by
  change scan hit4 (9583831 :: downCost.drop 6) 2 42522994 8274644 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 6) 2 42522994 8274644
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan hit4 (downCost.drop 5) 1 34012414 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan hit4 (downCost.drop 4) 2 42522994 8274644 = false := by
  change scan hit4 (8510580 :: downCost.drop 5) 2 42522994 8274644 = false
  exact scan_reassemble hit4 8510580 (downCost.drop 5) 2 42522994 8274644
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan hit4 (downCost.drop 3) 3 50797638 0 = false := by
  change scan hit4 (8274644 :: downCost.drop 4) 3 50797638 0 = false
  exact scan_reassemble hit4 8274644 (downCost.drop 4) 3 50797638 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan hit4 (downCost.drop 10) 2 43017371 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan hit4 (downCost.drop 10) 1 31902826 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan hit4 (downCost.drop 9) 2 43017371 7780267 = false := by
  change scan hit4 (11114545 :: downCost.drop 10) 2 43017371 7780267 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 10) 2 43017371 7780267
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan hit4 (downCost.drop 9) 1 32202345 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan hit4 (downCost.drop 8) 2 43017371 7780267 = false := by
  change scan hit4 (10815026 :: downCost.drop 9) 2 43017371 7780267 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 9) 2 43017371 7780267
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan hit4 (downCost.drop 8) 1 32693798 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan hit4 (downCost.drop 7) 2 43017371 7780267 = false := by
  change scan hit4 (10323573 :: downCost.drop 8) 2 43017371 7780267 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 8) 2 43017371 7780267
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan hit4 (downCost.drop 7) 1 33239134 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan hit4 (downCost.drop 6) 2 43017371 7780267 = false := by
  change scan hit4 (9778237 :: downCost.drop 7) 2 43017371 7780267 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 7) 2 43017371 7780267
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan hit4 (downCost.drop 6) 1 33433540 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan hit4 (downCost.drop 5) 2 43017371 7780267 = false := by
  change scan hit4 (9583831 :: downCost.drop 6) 2 43017371 7780267 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 6) 2 43017371 7780267
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan hit4 (downCost.drop 5) 1 34506791 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan hit4 (downCost.drop 4) 2 43017371 7780267 = false := by
  change scan hit4 (8510580 :: downCost.drop 5) 2 43017371 7780267 = false
  exact scan_reassemble hit4 8510580 (downCost.drop 5) 2 43017371 7780267
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan hit4 (downCost.drop 4) 1 34742727 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan hit4 (downCost.drop 3) 2 43017371 7780267 = false := by
  change scan hit4 (8274644 :: downCost.drop 4) 2 43017371 7780267 = false
  exact scan_reassemble hit4 8274644 (downCost.drop 4) 2 43017371 7780267
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan hit4 (downCost.drop 2) 3 50797638 0 = false := by
  change scan hit4 (7780267 :: downCost.drop 3) 3 50797638 0 = false
  exact scan_reassemble hit4 7780267 (downCost.drop 3) 3 50797638 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan hit4 (downCost.drop 10) 2 43276124 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan hit4 (downCost.drop 10) 1 32161579 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan hit4 (downCost.drop 9) 2 43276124 7521514 = false := by
  change scan hit4 (11114545 :: downCost.drop 10) 2 43276124 7521514 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 10) 2 43276124 7521514
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan hit4 (downCost.drop 9) 1 32461098 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan hit4 (downCost.drop 8) 2 43276124 7521514 = false := by
  change scan hit4 (10815026 :: downCost.drop 9) 2 43276124 7521514 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 9) 2 43276124 7521514
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan hit4 (downCost.drop 8) 1 32952551 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan hit4 (downCost.drop 7) 2 43276124 7521514 = false := by
  change scan hit4 (10323573 :: downCost.drop 8) 2 43276124 7521514 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 8) 2 43276124 7521514
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan hit4 (downCost.drop 7) 1 33497887 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan hit4 (downCost.drop 6) 2 43276124 7521514 = false := by
  change scan hit4 (9778237 :: downCost.drop 7) 2 43276124 7521514 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 7) 2 43276124 7521514
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan hit4 (downCost.drop 6) 1 33692293 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan hit4 (downCost.drop 5) 2 43276124 7521514 = false := by
  change scan hit4 (9583831 :: downCost.drop 6) 2 43276124 7521514 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 6) 2 43276124 7521514
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan hit4 (downCost.drop 5) 1 34765544 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan hit4 (downCost.drop 4) 2 43276124 7521514 = false := by
  change scan hit4 (8510580 :: downCost.drop 5) 2 43276124 7521514 = false
  exact scan_reassemble hit4 8510580 (downCost.drop 5) 2 43276124 7521514
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan hit4 (downCost.drop 4) 1 35001480 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan hit4 (downCost.drop 3) 2 43276124 7521514 = false := by
  change scan hit4 (8274644 :: downCost.drop 4) 2 43276124 7521514 = false
  exact scan_reassemble hit4 8274644 (downCost.drop 4) 2 43276124 7521514
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan hit4 (downCost.drop 3) 1 35495857 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan hit4 (downCost.drop 2) 2 43276124 7521514 = false := by
  change scan hit4 (7780267 :: downCost.drop 3) 2 43276124 7521514 = false
  exact scan_reassemble hit4 7780267 (downCost.drop 3) 2 43276124 7521514
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan hit4 (downCost.drop 1) 3 50797638 0 = false := by
  change scan hit4 (7521514 :: downCost.drop 2) 3 50797638 0 = false
  exact scan_reassemble hit4 7521514 (downCost.drop 2) 3 50797638 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan hit4 (downCost.drop 10) 2 45000625 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan hit4 (downCost.drop 10) 1 33886080 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan hit4 (downCost.drop 9) 2 45000625 5797013 = false := by
  change scan hit4 (11114545 :: downCost.drop 10) 2 45000625 5797013 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 10) 2 45000625 5797013
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan hit4 (downCost.drop 9) 1 34185599 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan hit4 (downCost.drop 8) 2 45000625 5797013 = false := by
  change scan hit4 (10815026 :: downCost.drop 9) 2 45000625 5797013 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 9) 2 45000625 5797013
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan hit4 (downCost.drop 8) 1 34677052 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan hit4 (downCost.drop 7) 2 45000625 5797013 = false := by
  change scan hit4 (10323573 :: downCost.drop 8) 2 45000625 5797013 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 8) 2 45000625 5797013
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan hit4 (downCost.drop 7) 1 35222388 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan hit4 (downCost.drop 6) 2 45000625 5797013 = false := by
  change scan hit4 (9778237 :: downCost.drop 7) 2 45000625 5797013 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 7) 2 45000625 5797013
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan hit4 (downCost.drop 6) 1 35416794 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan hit4 (downCost.drop 5) 2 45000625 5797013 = false := by
  change scan hit4 (9583831 :: downCost.drop 6) 2 45000625 5797013 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 6) 2 45000625 5797013
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan hit4 (downCost.drop 5) 1 36490045 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan hit4 (downCost.drop 4) 2 45000625 5797013 = false := by
  change scan hit4 (8510580 :: downCost.drop 5) 2 45000625 5797013 = false
  exact scan_reassemble hit4 8510580 (downCost.drop 5) 2 45000625 5797013
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan hit4 (downCost.drop 4) 1 36725981 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan hit4 (downCost.drop 3) 2 45000625 5797013 = false := by
  change scan hit4 (8274644 :: downCost.drop 4) 2 45000625 5797013 = false
  exact scan_reassemble hit4 8274644 (downCost.drop 4) 2 45000625 5797013
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan hit4 (downCost.drop 3) 1 37220358 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan hit4 (downCost.drop 2) 2 45000625 5797013 = false := by
  change scan hit4 (7780267 :: downCost.drop 3) 2 45000625 5797013 = false
  exact scan_reassemble hit4 7780267 (downCost.drop 3) 2 45000625 5797013
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan hit4 (downCost.drop 2) 1 37479111 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan hit4 (downCost.drop 1) 2 45000625 5797013 = false := by
  change scan hit4 (7521514 :: downCost.drop 2) 2 45000625 5797013 = false
  exact scan_reassemble hit4 7521514 (downCost.drop 2) 2 45000625 5797013
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan hit4 (downCost.drop 0) 3 50797638 0 = false := by
  change scan hit4 (5797013 :: downCost.drop 1) 3 50797638 0 = false
  exact scan_reassemble hit4 5797013 (downCost.drop 1) 3 50797638 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143873082 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143873082 71041184 3 4 21098794 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([5797013,7521514,7780267] : List ℕ).toFinset downCost.toFinset 3 7780267 21098794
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
