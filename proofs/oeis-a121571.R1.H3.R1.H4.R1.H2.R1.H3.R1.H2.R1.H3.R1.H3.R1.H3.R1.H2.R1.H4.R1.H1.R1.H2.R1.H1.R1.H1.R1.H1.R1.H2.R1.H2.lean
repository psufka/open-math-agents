import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 145710914+69203352 := by decide +kernel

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

private def hit5Block0 (q : ℕ) : Bool := packedDemand 0x211144e421b56484355e9084c6c2104abe4205920840040907d0ba20f935441f0e4883b88d9076be020eb9a641d25c883a366907294520e4a0a41c166c837428906d76020dabdc41b1d90835cf8106b58120d40ae41a6d7c834c5d1067f0820cf694419078082e211905832f20ad5884156b2482a82f90546ba20a69e8414b078828fd39051cd120a345841423dc827c4d104f3a2209e1fa41308b48246231047981 q 6 0 48
private def hit5Block1 (q : ℕ) : Bool := packedDemand 0x218cbb6431948c861c1510c24ed2184374430420486004e90bd9902179a3c42eecb085d8cb90ba114216cfaa42d89b885a9ab90b4617216275242bf68c855e3890ab75a2150530429a184852c7010a560a214a16a4293e40851c4d10a347821463a64274aac84e803109b18e21323f6426436c84c54090982e4212fb1e425d22c84b2ba10955e62128792424bb30848248109033f211d2dc4234408846661108a7d3 q 6 0 48
private def hit5Block2 (q : ℕ) : Bool := packedDemand 0x221d67c4432944885d9d110b86e221468844289a0884f26110942d220ce38440bb9087fa2a90fef0021faffc43f5b9487decc10fa85121edb6243cbdc08785f210ef98921d0f72439fe9c873b8e10e4c9821c8ede4391d0c87179410e0fb621bd1524379f3486e93b90dce4421b949c436fcb486ddcc10da78921b4d364361b7086ba2490d67f521ac5bc434e6e8868e2510cfc39219bff84331e4086467410c8387 q 6 0 48
private def hit5Block3 (q : ℕ) : Bool := packedDemand 0x22ba016456f8648adbcf915b48422b3512455ab088a941c9150090229dfb645365d88a53cc1148259228d93e451ad388a293e91434d12283be4450559c89f2dd113b47b227684c44e35b889c03e11346b6226740a44cc6e48971b3912e0c2225b25444b4fbc8958c0912aedc225558044a3450893b1a9126daa224b86a448f7f48901b711200c9223f8284479c5c88f1ac9117fc4222e8104456b30888451110f2f3 q 6 0 48
private def hit5Block4 (q : ℕ) : Bool := packedDemand 0x236171e46986608d2214119f1ed233cf6c4678b588ced82919c085233567c46607088ca6069193cf623264ba4648e9c8c8f799191c09231f8ec463d3f08c7280918d00423195da46231808c3d1191875e323049e045fae588bf55d117d89d22f54ec45e9bf48bc4e4917773622ed15845d067c8b9e53917375222e3e6e45b3f908b653e916979822cd61445996c88b24bc1163a6122c54cc45892008b0ffe1161f69 q 6 0 48
private def hit5Block5 (q : ℕ) : Bool := packedDemand 0x2405aa64808ba48ff54c11fea6823fb70247f4d748fe4bd91fba8c23f44dc47e75d88fcd6891f860123f000c47df5848faf6811f46b923e386a47a88508f42a311e6e3b23c96ec47923448f186d11e2e3523c41be47861b88ef45391dd99023b8888476dc4c8ec8be91d3cf2239cfa6473705c8e66b711cb34c238e162470f1748e032d91bf7912379e5646e0ac48daedc91b5c642366fc846cb8308d92d391b20e4 q 6 0 48
private def hit5Block6 (q : ℕ) : Bool := packedDemand 0x24b0b3c495830092944a12523d1249cf404933cd4925f9d124870224908304920a5c9232429245d0b248aadc4911c54920ae0123ffba247bbe448f5c6891df4412384af246a34e48cff8c919a1b9231ef6245efd248a5870913e8812243a52444fba487fe9c90f6f0921e50b243a6324873b6490d4f51218c7a2431016485ad1090814c120d2d1241350a48241209046c51206df7240d13e48199f49026329203d4e q 6 0 48
private def hit5Block7 (q : ℕ) : Bool := packedDemand 0x25520ee4aa0cec953c0d12a696a25480764a88388950de5929ed55253bcdc4a731a094dea8929b5262534ab64a6818c94cc74929964425311dc4a52698948f91128f66c251e22e4a363f09464b7128ba572514a024a23888943c929281b5b250188849ffc1093ca3512789d024e239a49bab00936993926d05b24da0a249b051093560d1268db624d11e6499ce789335061263bd124c74be4987984930621125c9a7 q 6 0 48
private def hit5Block8 (q : ℕ) : Bool := packedDemand 0x25fd54c4bf325097ccd792f67c925ec75a4bd538c97a30092f3f2925e58fa4bc9a5c9773f892ed22225d736c4ba711897438292e5ff825c054e4b7837c96edc692dabe025b57684b5d09c96aa4a12d4d1a25a6e484b4dba096995a92d2ebf25a40124b39f449669a992c524e2588d244b0b55896014a12bf0ce257cff04af581895d66b92b8af82570c564add3c89582c292b02e0255d02a4ab95c095636f92aaa88 q 6 0 48
private def hit5Block9 (q : ℕ) : Bool := packedDemand 0x26bd6944d6d58c9ad6f49359dee26b11e24d60f689a9a111350872268f60e4d194049a31b1934544c26860464d08f3c9a0f5c133f631267e2fa4cee04c99db77133836a265e8084cb93b4995ea2132ab27264766c4c8e180990f2413214292641e624c79c6098e90d931a26e262e8a24c58214989eca130edad26121464c22f809836899304faf2607d7c4c0f530981cb49302ec2260429c4c01ed497ffd192ffac3 q 6 0 48
private def hit5Block10 (q : ℕ) : Bool := packedDemand 0x2782f7a4ef54889dd2ad93b6372276c5a44ed02049d80df13ae722275ae4e4eb08a89d5e7913a9c0527524fa4e9d3e09d380013a6d5b273ebbe4e672709cb55b13957d0272acbc4e4bda89c5e51938b07e2713e664e25b389c440c13860e726fe1a24df7a509bdd2e937aecd26f5d424de7fe09bbb8a137500726e45ec4dc6a149b8773936ee3a26dd57c4db6e9c9b4de1936797226caa764d8c10c9b1777135f36e q 6 0 48
private def hit5Block11 (q : ℕ) : Bool := packedDemand 0x283c8ae5078604a0dea5141a2e5282b6fa50475c8a0872d9410002281e1d65037b30a04f581409007280b0504fffbd89ffc6813ff65b27fafc64ff54f89fe93413fcd1027f61ac4feb8c49fd0df93fa0db27f23884fe2f789fc36393f598c27e9e124fcdc3c9f8f7e93ee84a27da4884fa44489f316b93e573927c48624f7a6dc9ea68c13cf63b279cc804f36f589e6c9893ca5a327942c64f1f1d09e29df13c364e q 6 0 48
private def hit5Block12 (q : ℕ) : Bool := packedDemand 0x29087ca5210500a416ef948271e29012e451fca4ca3f504147bbcd28f74b651e7974a3bfe6147637528df25051aa240a34bad946763e28ccf385195aaca327989463f3628c7276518d330a30d55146029328bb01e51755a8a2aef71452f6d28a0956513a83ca26298944bfdf2893de451255a8a2442114477e5288e5da50f23d8a1e1d0943ab86287182850de8c4a1b28394322f928566d650a2c14a12e2d141f3be q 6 0 48
private def hit5Block13 (q : ℕ) : Bool := packedDemand 0x29b8d1c5363c04a6be8f14d67f429ace305352640a692f314d0627299ec72533ce50a65c8294cb3b0299372a5321604a6236d94bf816297c8dc52f00dca5d06f14b6705296bcd452d31a4a59ff914b3d4d29674ee52c817ca58c7294b1640296229052c2fcca579ec14a92f4294d872528e94ca4fc90949e7ac293678652692b0a4c62014951f6292a38c524c364a484e6148ff7f291f9b452354c4a4570b94865c4 q 6 0 48
private def hit5Block14 (q : ℕ) : Bool := packedDemand 0x2abc9fa5575120aadcd6155a9b12ab479655652d0aaa7dd95536ea2aa33a8551bc98aa33c715464e92a87a8054faa64a9e3ea15394942a71e5a54d6a88a98714152e9302a5cfb654961d4a91866151f5802a3da1e546fae8a8dea4151a14a2a305725459988a86d0b950aa6a2a10fda541e4aca8290f14ff05129fb5f853e7768a7bb1894f641429e64b453cc414a7815694ef42329d9a2c53b2078a7500294e8b08 q 6 0 48
private def hit5Block15 (q : ℕ) : Bool := packedDemand 0x2bb8e905765ee4aecbc095d5d8f2ba222a573ab20ae57a415c8e2b2b8ce3c5712ac4ae211315c12792b7dff856f8394ad881315add1e2b55aae56a93c8acf071959a0c72b3243c5659c04acad2815935612b2021a563dc40ac6801958cf272b19616562f104ac517915893db2b11bea5617920ac2dd195821142b0377e5600e90abfcb715728ed2ae4c9055c2360ab5b4e956b4782ac9e5e55842f4aafd81955e857 q 6 0 48
private def hit5Block16 (q : ℕ) : Bool := packedDemand 0x2cb1c3c5959c10b2a479164fa2d2c9c016593097cb2517a964691c2c89d005909140b201b1963dc562c72a1658d85f4b1ae9e963384e2c5a1e458a43f0b1472b96270e72c43d58585fbc8b0bc6616157df2c29190584c348b095ed16129352c243765844700b085e296107562c103c658191ccafeb9a95fbc992bed36657d6b30afa95415f1cc12be2a8e57c1530af4dc015e76372bcb7a457932ecaefac195dcac1 q 6 0 48
private def hit5Block17 (q : ℕ) : Bool := packedDemand 0x2dc37225b4abfcb679b916ccc652d927d25b24510b639ea16beb472d7d3e45aeb284b5a5da96b24a82d585b65aa1340b53fbd96a70642d4cec05a7dd94b4d640969728f2d2bb245a460d0b47fe416879242d09f505a0e688b40bab967f8702cfec7459f3cb4b3e51a967acc52cf354c59e2e3cb3ac0596691182ccd4165997664b326cf166452d2cc2acc5983404b3041f165f2e92cbc7a4596ec70b2dae39659dac q 6 0 48
private def hit5Block18 (q : ℕ) : Bool := packedDemand 0x2ed33a05d86c38baf66f975752e2eabee85d53320ba8a48175083c2e8e6a25d192a0b9ef9a973d3972e75edc5ce86c4b9babe173607f2e6056a5cbce78b9394c972629e2e49b425c7e49cb8fc69171d21a2e39a445c4a04cb8919597121b92e23bac5c416ecb87b16970bae12e090345bfb178b7dc5a16fb68f2ded3e25bbf468b7738a16ee2f82dd8a985bab9b4b755e416ea5e22dd2d965b9d8d4b7338f16e3901 q 6 0 48
private def hit5Block19 (q : ℕ) : Bool := packedDemand 0x30178a060272f4c04aa19808da630110a2601c0d8bfe65b97f781b2feeafe5fd3ed4bfa3a217f3ba62fe42145fc5df4bf33ca97de2222fbb5505f72ab4bee25917dc0432fb46f85f58384be481117c75862f8cb165f14238be09dc97bfbbf2f6a8da5ec830cbd408497a4b072f4787a5e859f0bd09eb97a11c82f3de965e68440bc547497899d22f0d4165e16e04bc1a3a17807632eec16a5dd777cbb9cd417714b0 q 6 0 48
private def hit5Block20 (q : ℕ) : Bool := packedDemand 0x315306062a2cf8c5448c989e3ec3139f48626e678c4bc361894a3131259826242e2cc432c718804a230fca1e61f7654c3e6cd187c33030ef79061d8f38c39d8c1871da830dfe2e61af744c35e3e186787330c2d4c617d624c2e73e18579d730aaeb46142254c27947984b15d3095d70611fc2cc2223e182f97c305918860b17b8c155eb182a1b7305397e608077cc0c18e98163a2302c198604f254c06e9e980dac8 q 6 0 48
private def hit5Block21 (q : ℕ) : Bool := packedDemand 0x32a45f0651ce68c9f94a993e6d93279b3a64d3478c989ef992d9ed324d0f66499c98c8f0411917eb5322d8b46457660c89b459912c3e3217ed26423210c82d4f1902e693203ea464065b0c80b6398fe71a31f591663c7494c77abe18eb1bf31d03f0639cdb8c730c598e4c6131c8ed2638294cc6ed5318ccbb131991b66329290c64fd618c04cc317eb6a62fc180c5ec2298b7761316c96a62d3ee0c5701518abf3d q 6 0 48
private def hit5Block22 (q : ℕ) : Bool := packedDemand 0x348397668ade64d108239a20da2343e0646859e94d07c0b9a0cfb134190266828418d0009719f55ac33cf7dc678723ccefac119dd08a33b980c6764ed4cea34999d2923339a8d266fd24ccdecfb99bc9fc337238866dbd1ccdb01819b20823351ee266a14d0cd2ec599a5c69334447e6686738ccf503999af7833169586603568cbeec99979b0a32dea5465b3310cb541c196a59332be69a6559e88caa9c999552a5 q 6 0 48
private def hit5Block23 (q : ℕ) : Bool := packedDemand 0x36289e66c4b21cd84e909b0757836074586c094bcd7e3b29af92da35c3f506b799a4d6bc2b1ad75b13599f686b0c088d6099a1ac0915356d5246ada4f4d59d729a9efaf353093c6a57644d4ac4c9a93415351b9ba6a2ba88d448991a7f86f34f2d4469dd614d3a73c1a7498034e885669d0818d399059a72c1034daeac69b20fcd344489a6728b34c6e7e698c564d311211a5f78034bb9c869711e0d23cbc1a45f56 q 6 0 48
private def hit5Block24 (q : ℕ) : Bool := packedDemand 0x38c7a38718ef1ce2f6811c595ca3890fc070f0f1ce1c8219c3812c384901e7088408e10e051c0d5a8380b910700d088dfb8431bf4c0237d8d1e6faa47cdec0801bd616d37ab3e66f527e0de9a7d9bce02c378745e6f03db4ddd11d9bb2f74375a7706ea13ccdccae39b94e7837050686e06474db6d961b6d2a136d45e86d5b664daabdf1b4cc1336927b66cd7a00d958c79b2ac3a365283e6c83200d8e6761b19f4e q 6 0 48
private def hit5Block25 (q : ℕ) : Bool := packedDemand 0x3bdb3de77b53dcee62ef1dc13983b809de76dcf78ed83561da93e53b332327616ca0ec19fb9d78ca53ac981e758dc48eb03b29d4d20a3a94486750c62ce9a6741d2ebfc3a589de74842ace8d2959d0ab8939fdfde73f67a4e7cf4e9cf98b739eccca73caf58e718851cd8419399e6327337870e5b7d59cad8953959e0672a7d58e5174f1c8e90f39192f87230808e456061c7a23e38f07da71d7380e37d899c6a89c q 6 0 48
private def hit5Block26 (q : ℕ) : Bool := packedDemand 0x414afc0826b7a504342d208414d40e4312815b13501803ba025a7a403850c80153ccff22ed1f7bf993ef30d07d969dcfb29031f6223f3e9d9c87d0ffccf9cafe1f22b853e23d327c42670f855e91ef04153dcbc307b3de84f62bc51ec4eff3d83ea47a8f418f481f49e8dcdc3d1afc87a0b7b4f4144c1e8107d3cd82a27981f70f2d0c69e543c33ca025078e7018f17b049e2f4b43c31f24780e864f005291df00fc q 6 0 48
private def hit5Block27 (q : ℕ) : Bool := packedDemand 0x9aa82f92f9c57a4d41d4496789a904e5811fea1f2373ee446ba2a28d4918116eeb1a2b217345378a289201cd11ed3b21fb96443ca88486461910bed39a17c57642b0d60851455508c7fb20e688641baf0c8370a25062eb3a0bbd02 q 6 0 27
private def hit5 (q : ℕ) : Bool := (if q < 21924616 then (if q < 19253671 then (if q < 17887987 then (if q < 17344467 then hit5Block0 q else (if q < 17597319 then hit5Block1 q else hit5Block2 q)) else (if q < 18555108 then (if q < 18227049 then hit5Block3 q else hit5Block4 q) else (if q < 18890062 then hit5Block5 q else hit5Block6 q))) else (if q < 20312942 then (if q < 19573384 then hit5Block7 q else (if q < 19921603 then hit5Block8 q else hit5Block9 q)) else (if q < 21099454 then (if q < 20723278 then hit5Block10 q else hit5Block11 q) else (if q < 21521860 then hit5Block12 q else hit5Block13 q)))) else (if q < 25870141 then (if q < 23436716 then (if q < 22407255 then hit5Block14 q else (if q < 22923969 then hit5Block15 q else hit5Block16 q)) else (if q < 24581296 then (if q < 24000769 then hit5Block17 q else hit5Block18 q) else (if q < 25221832 then hit5Block19 q else hit5Block20 q))) else (if q < 28417870 then (if q < 26563237 then hit5Block21 q else (if q < 27549526 then hit5Block22 q else hit5Block23 q)) else (if q < 31391996 then (if q < 29796508 then hit5Block24 q else hit5Block25 q) else (if q < 34323714 then hit5Block26 q else hit5Block27 q)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 145710914 17070315 hit5) (upCost.drop 0) 5 52133037 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan hit5 (downCost.drop 15) 3 40542398 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan hit5 (downCost.drop 15) 2 28041975 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan hit5 (downCost.drop 14) 3 40542398 0 = false := by
  change scan hit5 (12500423 :: downCost.drop 15) 3 40542398 0 = false
  exact scan_reassemble hit5 12500423 (downCost.drop 15) 3 40542398 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan hit5 (downCost.drop 14) 2 28540239 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan hit5 (downCost.drop 13) 3 40542398 0 = false := by
  change scan hit5 (12002159 :: downCost.drop 14) 3 40542398 0 = false
  exact scan_reassemble hit5 12002159 (downCost.drop 14) 3 40542398 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan hit5 (downCost.drop 13) 2 28652744 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan hit5 (downCost.drop 12) 3 40542398 0 = false := by
  change scan hit5 (11889654 :: downCost.drop 13) 3 40542398 0 = false
  exact scan_reassemble hit5 11889654 (downCost.drop 13) 3 40542398 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan hit5 (downCost.drop 12) 2 29018109 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan hit5 (downCost.drop 11) 3 40542398 0 = false := by
  change scan hit5 (11524289 :: downCost.drop 12) 3 40542398 0 = false
  exact scan_reassemble hit5 11524289 (downCost.drop 12) 3 40542398 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan hit5 (downCost.drop 11) 2 29427853 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan hit5 (downCost.drop 10) 3 40542398 0 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 3 40542398 0 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 3 40542398 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan hit5 (downCost.drop 11) 2 29727372 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan hit5 (downCost.drop 11) 1 18612827 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan hit5 (downCost.drop 10) 2 29727372 10815026 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 29727372 10815026 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 29727372 10815026
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan hit5 (downCost.drop 9) 3 40542398 0 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 3 40542398 0 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 3 40542398 0
    (by decide) (by decide) down5Chunk10 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan hit5 (downCost.drop 11) 2 30218825 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan hit5 (downCost.drop 11) 1 19104280 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan hit5 (downCost.drop 10) 2 30218825 10323573 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 30218825 10323573 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 30218825 10323573
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan hit5 (downCost.drop 10) 1 19403799 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan hit5 (downCost.drop 9) 2 30218825 10323573 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 30218825 10323573 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 30218825 10323573
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan hit5 (downCost.drop 8) 3 40542398 0 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 3 40542398 0 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 3 40542398 0
    (by decide) (by decide) down5Chunk14 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan hit5 (downCost.drop 11) 2 30764161 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan hit5 (downCost.drop 11) 1 19649616 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan hit5 (downCost.drop 10) 2 30764161 9778237 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 30764161 9778237 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 30764161 9778237
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan hit5 (downCost.drop 10) 1 19949135 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan hit5 (downCost.drop 9) 2 30764161 9778237 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 30764161 9778237 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 30764161 9778237
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan hit5 (downCost.drop 9) 1 20440588 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan hit5 (downCost.drop 8) 2 30764161 9778237 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 30764161 9778237 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 30764161 9778237
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan hit5 (downCost.drop 7) 3 40542398 0 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 3 40542398 0 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 3 40542398 0
    (by decide) (by decide) down5Chunk20 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan hit5 (downCost.drop 11) 2 30958567 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan hit5 (downCost.drop 11) 1 19844022 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan hit5 (downCost.drop 10) 2 30958567 9583831 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 30958567 9583831 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 30958567 9583831
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan hit5 (downCost.drop 10) 1 20143541 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan hit5 (downCost.drop 9) 2 30958567 9583831 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 30958567 9583831 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 30958567 9583831
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan hit5 (downCost.drop 9) 1 20634994 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan hit5 (downCost.drop 8) 2 30958567 9583831 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 30958567 9583831 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 30958567 9583831
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan hit5 (downCost.drop 8) 1 21180330 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan hit5 (downCost.drop 7) 2 30958567 9583831 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 30958567 9583831 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 30958567 9583831
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan hit5 (downCost.drop 6) 3 40542398 0 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 3 40542398 0 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 3 40542398 0
    (by decide) (by decide) down5Chunk28 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan hit5 (downCost.drop 11) 2 32031818 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan hit5 (downCost.drop 11) 1 20917273 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan hit5 (downCost.drop 10) 2 32031818 8510580 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 32031818 8510580 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 32031818 8510580
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan hit5 (downCost.drop 10) 1 21216792 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan hit5 (downCost.drop 9) 2 32031818 8510580 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 32031818 8510580 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 32031818 8510580
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan hit5 (downCost.drop 9) 1 21708245 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan hit5 (downCost.drop 8) 2 32031818 8510580 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 32031818 8510580 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 32031818 8510580
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan hit5 (downCost.drop 8) 1 22253581 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan hit5 (downCost.drop 7) 2 32031818 8510580 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 32031818 8510580 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 32031818 8510580
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan hit5 (downCost.drop 7) 1 22447987 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan hit5 (downCost.drop 6) 2 32031818 8510580 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 32031818 8510580 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 32031818 8510580
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan hit5 (downCost.drop 5) 3 40542398 0 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 3 40542398 0 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 3 40542398 0
    (by decide) (by decide) down5Chunk38 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan hit5 (downCost.drop 11) 2 32267754 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan hit5 (downCost.drop 11) 1 21153209 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan hit5 (downCost.drop 10) 2 32267754 8274644 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 32267754 8274644 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 32267754 8274644
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan hit5 (downCost.drop 10) 1 21452728 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan hit5 (downCost.drop 9) 2 32267754 8274644 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 32267754 8274644 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 32267754 8274644
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan hit5 (downCost.drop 9) 1 21944181 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan hit5 (downCost.drop 8) 2 32267754 8274644 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 32267754 8274644 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 32267754 8274644
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan hit5 (downCost.drop 8) 1 22489517 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan hit5 (downCost.drop 7) 2 32267754 8274644 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 32267754 8274644 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 32267754 8274644
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan hit5 (downCost.drop 7) 1 22683923 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan hit5 (downCost.drop 6) 2 32267754 8274644 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 32267754 8274644 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 32267754 8274644
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan hit5 (downCost.drop 6) 1 23757174 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan hit5 (downCost.drop 5) 2 32267754 8274644 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 32267754 8274644 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 32267754 8274644
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan hit5 (downCost.drop 4) 3 40542398 0 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 3 40542398 0 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 3 40542398 0
    (by decide) (by decide) down5Chunk50 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan hit5 (downCost.drop 11) 2 32762131 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan hit5 (downCost.drop 11) 1 21647586 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan hit5 (downCost.drop 10) 2 32762131 7780267 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 32762131 7780267 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 32762131 7780267
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan hit5 (downCost.drop 10) 1 21947105 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan hit5 (downCost.drop 9) 2 32762131 7780267 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 32762131 7780267 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 32762131 7780267
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan hit5 (downCost.drop 9) 1 22438558 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan hit5 (downCost.drop 8) 2 32762131 7780267 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 32762131 7780267 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 32762131 7780267
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan hit5 (downCost.drop 8) 1 22983894 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan hit5 (downCost.drop 7) 2 32762131 7780267 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 32762131 7780267 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 32762131 7780267
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan hit5 (downCost.drop 7) 1 23178300 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan hit5 (downCost.drop 6) 2 32762131 7780267 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 32762131 7780267 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 32762131 7780267
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan hit5 (downCost.drop 6) 1 24251551 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan hit5 (downCost.drop 5) 2 32762131 7780267 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 32762131 7780267 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 32762131 7780267
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan hit5 (downCost.drop 5) 1 24487487 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan hit5 (downCost.drop 4) 2 32762131 7780267 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 32762131 7780267 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 32762131 7780267
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan hit5 (downCost.drop 3) 3 40542398 0 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 3 40542398 0 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 3 40542398 0
    (by decide) (by decide) down5Chunk64 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan hit5 (downCost.drop 11) 2 33020884 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan hit5 (downCost.drop 11) 1 21906339 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan hit5 (downCost.drop 10) 2 33020884 7521514 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 33020884 7521514 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 33020884 7521514
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan hit5 (downCost.drop 10) 1 22205858 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan hit5 (downCost.drop 9) 2 33020884 7521514 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 33020884 7521514 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 33020884 7521514
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan hit5 (downCost.drop 9) 1 22697311 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan hit5 (downCost.drop 8) 2 33020884 7521514 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 33020884 7521514 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 33020884 7521514
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan hit5 (downCost.drop 8) 1 23242647 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan hit5 (downCost.drop 7) 2 33020884 7521514 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 33020884 7521514 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 33020884 7521514
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan hit5 (downCost.drop 7) 1 23437053 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan hit5 (downCost.drop 6) 2 33020884 7521514 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 33020884 7521514 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 33020884 7521514
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan hit5 (downCost.drop 6) 1 24510304 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan hit5 (downCost.drop 5) 2 33020884 7521514 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 33020884 7521514 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 33020884 7521514
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan hit5 (downCost.drop 5) 1 24746240 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan hit5 (downCost.drop 4) 2 33020884 7521514 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 33020884 7521514 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 33020884 7521514
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan hit5 (downCost.drop 4) 1 25240617 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan hit5 (downCost.drop 3) 2 33020884 7521514 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 33020884 7521514 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 33020884 7521514
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan hit5 (downCost.drop 2) 3 40542398 0 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 3 40542398 0 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 3 40542398 0
    (by decide) (by decide) down5Chunk80 down5Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan hit5 (downCost.drop 11) 2 34745385 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan hit5 (downCost.drop 11) 1 23630840 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan hit5 (downCost.drop 10) 2 34745385 5797013 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 34745385 5797013 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 34745385 5797013
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan hit5 (downCost.drop 10) 1 23930359 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan hit5 (downCost.drop 9) 2 34745385 5797013 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 34745385 5797013 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 34745385 5797013
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan hit5 (downCost.drop 9) 1 24421812 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan hit5 (downCost.drop 8) 2 34745385 5797013 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 34745385 5797013 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 34745385 5797013
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan hit5 (downCost.drop 8) 1 24967148 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan hit5 (downCost.drop 7) 2 34745385 5797013 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 34745385 5797013 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 34745385 5797013
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan hit5 (downCost.drop 7) 1 25161554 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan hit5 (downCost.drop 6) 2 34745385 5797013 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 34745385 5797013 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 34745385 5797013
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan hit5 (downCost.drop 6) 1 26234805 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan hit5 (downCost.drop 5) 2 34745385 5797013 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 34745385 5797013 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 34745385 5797013
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan hit5 (downCost.drop 5) 1 26470741 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan hit5 (downCost.drop 4) 2 34745385 5797013 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 34745385 5797013 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 34745385 5797013
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan hit5 (downCost.drop 4) 1 26965118 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan hit5 (downCost.drop 3) 2 34745385 5797013 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 34745385 5797013 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 34745385 5797013
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan hit5 (downCost.drop 3) 1 27223871 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan hit5 (downCost.drop 2) 2 34745385 5797013 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 2 34745385 5797013 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 2 34745385 5797013
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan hit5 (downCost.drop 1) 3 40542398 0 = false := by
  change scan hit5 (5797013 :: downCost.drop 2) 3 40542398 0 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 2) 3 40542398 0
    (by decide) (by decide) down5Chunk98 down5Chunk117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan hit5 (downCost.drop 11) 2 36790610 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan hit5 (downCost.drop 11) 1 25676065 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan hit5 (downCost.drop 10) 2 36790610 3751788 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 36790610 3751788 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 36790610 3751788
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan hit5 (downCost.drop 10) 1 25975584 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan hit5 (downCost.drop 9) 2 36790610 3751788 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 36790610 3751788 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 36790610 3751788
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan hit5 (downCost.drop 9) 1 26467037 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan hit5 (downCost.drop 8) 2 36790610 3751788 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 36790610 3751788 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 36790610 3751788
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan hit5 (downCost.drop 8) 1 27012373 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan hit5 (downCost.drop 7) 2 36790610 3751788 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 36790610 3751788 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 36790610 3751788
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan hit5 (downCost.drop 7) 1 27206779 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan hit5 (downCost.drop 6) 2 36790610 3751788 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 36790610 3751788 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 36790610 3751788
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan hit5 (downCost.drop 6) 1 28280030 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan hit5 (downCost.drop 5) 2 36790610 3751788 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 36790610 3751788 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 36790610 3751788
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan hit5 (downCost.drop 5) 1 28515966 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan hit5 (downCost.drop 4) 2 36790610 3751788 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 36790610 3751788 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 36790610 3751788
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan hit5 (downCost.drop 4) 1 29010343 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan hit5 (downCost.drop 3) 2 36790610 3751788 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 36790610 3751788 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 36790610 3751788
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan hit5 (downCost.drop 3) 1 29269096 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan hit5 (downCost.drop 2) 2 36790610 3751788 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 2 36790610 3751788 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 2 36790610 3751788
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan hit5 (downCost.drop 2) 1 30993597 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan hit5 (downCost.drop 1) 2 36790610 3751788 = false := by
  change scan hit5 (5797013 :: downCost.drop 2) 2 36790610 3751788 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 2) 2 36790610 3751788
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan hit5 (downCost.drop 0) 3 40542398 0 = false := by
  change scan hit5 (3751788 :: downCost.drop 1) 3 40542398 0 = false
  exact scan_reassemble hit5 3751788 (downCost.drop 1) 3 40542398 0
    (by decide) (by decide) down5Chunk118 down5Chunk139

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 145710914 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 145710914 69203352 3 5 17070315 28660954 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := SparseExchangePoints.answer
