import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 144333890+70580376 := by decide +kernel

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

private def hit5Block0 (q : ℕ) : Bool := packedDemand 0x28dd43051b546ca352b7146775128cc70a5190250a2f85694593a328b1dc0515c04ca2a95794541be28a8098514f1a4a298e1145244e28a156a5140a8ca27ee1944eda62899f2851272bca2356494466ad288afc65112404a221149442f7d288532e50fabc4a1ea91143bcb62873e8c50e2814a1b17c14305a7285c7be50b7a34a15770142aeb4284ee4e5095e50a1280d1423a2428473d0508d6d4a118df9422309 q 6 0 48
private def hit5Block1 (q : ℕ) : Bool := packedDemand 0x299c328532f574a658e694cb1a129945f0531e850a6298394c25f62983b0a530479ca5f89d14bedbe297bd4e52e7b0ca5be3914b583b296668652cc7b8a57b3714aee4a29570c652ac3a4a5507714a8bf12950db4528dc88a505b91497e07292d002525998ca4aba614933232924d9e52486e0a47c98948f47d2917626522e7b8a44335147f70428fcfda51f0110a3d7139473e3628e76c051c8520a38b949471231 q 6 0 48
private def hit5Block2 (q : ℕ) : Bool := packedDemand 0x2a8741e55087f4a9f5a5153d5442a7282454d975ca9ad1c95327312a5d96e5494060a8fc9d951e9402a3bdac54770c4a8d451951a4632a2fee85455af8a89ca71511abd2a1b044542a16ca8333915065d22a0870254012f8a7f51114fda2729f8a5453effc8a7cf8294f957d29eeff053dcc00a7b82d94ef8df29d3f38539b6d8a72d6814e595e29c64d4536fe8ca6d9bf14da23329b339c5362c60a6b1f394cf3d1 q 6 0 48
private def hit5Block3 (q : ℕ) : Bool := packedDemand 0x2b3da1e56720c4ace16f959a1f22b330d45662d08acbd7295975ed2b197ec5631a84ac57431588f142b0fa62561a01cac12fc957b66b2af1c0a55d7d68ab7b5f156e7572adc90255b0128ab52f29565e7d2ac40e4558456cab0181155f3eb2abc39855686c0aac9839555b282aa03ec553ef40aa7cad954dae32a9b07c55355a0aa6808154b3d62a9626255292fcaa51ed95494c42a91dbc552271caa2e461545209 q 6 0 48
private def hit5Block4 (q : ℕ) : Bool := packedDemand 0x2c01de657fdb60afcafa15f6f392be7aa657bf084af755615eb6c32bd4f5857a3d00af2a7b15e54c62bc67b25783330af013f95dffda2bbb062576c45caeb46215d46e52ba8880574c37cae950f15d0c722b9eb26573b420ae5f6695cbd5b2b942ba5720b30ae333a95bfc282b7572056e696cadbc9f15b6a9c2b6b35656d48c4ada11b15b3c3b2b66f9856c76a8ad82c995adb0f2b5b0d456983b8ad193695a07ab q 6 0 48
private def hit5Block5 (q : ℕ) : Bool := packedDemand 0x2ccd2c4597745cb2d6b51658aed2caf8565955478b279a8964ddfc2c941b4591e4c4b2338a164355a2c8680a59016b4b1fb91963d0162c7963c58e8c14b1c704162c98e2c5240258a0078b1357a1626a182c49920588a398b10493961f9392c3ed28586f014b0db581619e952c31102585276cb07d8b160e76e2c1866e5828f78b03502960616a2c09ed25810bc8b020269603d772c046be5806f94b00ca01601448 q 6 0 48
private def hit5Block6 (q : ℕ) : Bool := packedDemand 0x2db7e825b697c8b6cb6d96d90f52dac2905b57a8cb6920a16d1ebf2da0d485b3f1b8b615f696c29482d817b05aee674b5dbbc16b522f2d6277a5abf80cb575ab96ae7fd2d5ae905aaf2b0b5565896aa6cb2d52f685a94aecb51cf516a1cd42d2e44c5a5aa38b4b3f496940402d1db325a32b50b44bca168922d2d0bb445a044a0b3f618167eadb2ceb6ea59ccf30b37c40166f00f2cd837459b0120b3522516685b9 q 6 0 48
private def hit5Block7 (q : ℕ) : Bool := packedDemand 0x2ec29805d83b14bb052b17584e32eacee65d368d4ba5fcc9746cb32e8bb985d156a0ba0fe097418472e810985ce7a00b9bc9b9735ed22e69f765cbe20cb966e0972ca482e535725ca6a04b9304797214152e3db905c6c920b8c8959716a1e2e29b625c51498b88abc970f2fc2e1c7ca5c04c98b7f00f16fb0572df4fe45bb8f8cb751e396e951e2dcd4025b97540b71c3096e040d2dbf4205b74c0cb6e91396dce0b q 6 0 48
private def hit5Block8 (q : ℕ) : Bool := packedDemand 0x2f9a45a5f334d4be57e297c9da62f91d1e5f16c2cbdca0c17b6d0b2f6c1325ed4278bda41697b18662f620025ec2cf8bd7af497ae6d22f57c385eae31cbd505617a911e2f4d4085e92fc8bcfe96979e30b2f38abe5e697d4bcb60e17951802f24ea05e4198cbc6fab178980b2f0c8fa5e180f4bc1da7177d3f22ef27f85de455cbbb9f397721ac2ed03e45d9ef30bb2d6f9764bc82ec67a45d8bb68bb161a97624bb q 6 0 48
private def hit5Block9 (q : ℕ) : Bool := packedDemand 0x30c1176617e4b4c2def09854b1a309debc612eed0c25cc79846cf1308003460fa850c1f2fc183c84c30762da60ebb20c1d47118399cb306f26a60da878c19e009831e913045bfe607d9c8c0e7b298196e93032888605db50c07723980ecf23015f426013ad4c013d417fc5db2ff0fa05fe09ecbfb9b217f6a602fdf4ca5fabe04bf3ac797e60922fc36685f80b20bebe1217d52a82fa79445f4695cbe7db817cf93a q 6 0 48
private def hit5Block10 (q : ℕ) : Bool := packedDemand 0x320478663e1024c7a70398f3f3d31e32f863c5b5cc78a6418ef24b31d4820636afa4c6ce6918d6d0b31abd02634ddd0c6853198c63b5318c1be630f2a0c60bd818b9cd03163c1c62bbf7cc53c1718a62743149f906285e40c5059e1897651312cf5062388d4c46b4b988b26e3114962621e1f0c431bf98805b530fed3c61dd664c3b2cf18750a130df84e61bef48c36a8d186d02230c562661898acc3125c98620d6 q 6 0 48
private def hit5Block11 (q : ℕ) : Bool := packedDemand 0x334172a667d63cccda2e999b1b833304166651df0cbfe3e197cbc432f91dc65ebb58cbd25b9979fbf32e09be65a1874cb335119663cc32c7f2a65780f4caeee4195bf5032b3f7a656610ccac8531958b5132ae66c6533edcca3d8d994787f328a56a6512910ca1f53194240a32834fa64daa54c97291192dda83259b5a64b1ec8c961a1992a67c324c7c26464c88c8bc43191688b322a71c6445ae4c87f5f990576d q 6 0 48
private def hit5Block12 (q : ℕ) : Bool := packedDemand 0x346ecdc68d922cd1a7b09a34a693461aa668b7698d0e7589a1cbdb3434f486868ab0d083e61a0f8b5341e6c06836d14d03d309a067b5340a57067f8ca8cfe11e99f9b3033f1c7c67e3064cf737619ed2a433d793c679edb0cf269899e2fc133c1d16675a238ce83d119ce80f339c12a6734268ce631819c7ec8338cd9c670f860ce105419c021733781a266efdf0cdbdb999b19a6335f11266b45f0cd3e6b99a5a5a q 6 0 48
private def hit5Block13 (q : ℕ) : Bool := packedDemand 0x35f10686bd822cd7afb49af253f35e399c6bbb41cd7593c1adb7ac35a20b46b3824cd64f051abf82a3579f886aeace0d5d4499aaf64d354d5446a95a4cd52ad29aa25f8352ed346a3d654d474ec9a8d09d350a03c6a05b7cd3ee769a76b7b34ed44c69b8e08d340da9a66f5a34cc130698e62cd3179f1a5c26934b1f086957678d298b49a5225234a38d8694671cd2750d1a4af8b348404a68fe1f0d1da5f9a384f8 q 6 0 48
private def hit5Block14 (q : ℕ) : Bool := packedDemand 0x378f10a6f145e0de26401bc472b3788a0c6f0d42cde17881bbda56377967e6ee2e44ddbac59bb3a3f37668b26ec9508dd7d401badfe43758ef06e5f1e0dcb12b1b91fbb36f75326dc4d1cdb88511b6f33236cd54a6d7ec5cdae9589b5cb1336b480c6d410b8da2c561b37eee3663f1e6cbe208d969c51b2cf063652d6a6c9264cd916119b1d769361ef266c373dcd8667e1b094c4360e48e6c18cc0d811c11af9271 q 6 0 48
private def hit5Block15 (q : ℕ) : Bool := packedDemand 0x39f0fe673a631ce728bc1cd2b3439a383a72f78b0e5ead09cba5f4394e1327296af8e4e7899c996db390c30071ed23ce3d79d1c7971f38e1f0071b3fb0e351271c647f338c5f0e7168084e2bc3c1c53d2c38a505e7132994e24aed1c322a8385d2d2709ed58e13c589c1d2b4382664470458d0e0860a9c06d92380d87a700f794df79579be879e37cc1226f96e64df1b8a9bddfdd37b63446f650c8de7db79bc99a2 q 6 0 48
private def hit5Block16 (q : ℕ) : Bool := packedDemand 0x3c85dac78cd028f1438c9e1f6193c3c238781caacefedca9dfd2033bf44ac77cc678eef6079ddcc7c3bb8a04776bc30ee529f1dc86ed3b8bfc076ff84cedd5ce1db401c3b67d8e76bc008ed4c651d98ae03b18d8e7624d0cec42161d74b0f3ae480475c7c28eaec541d55f883aa6e44751ce18ea27811d3c98f3a7583e74a1000e932369d25cf33a499f0748dfece8f1961d13d2f3a224da74294ece8193a1cfd6b8 q 6 0 48
private def hit5Block17 (q : ℕ) : Bool := packedDemand 0x3fe800c7f81ba4feefee1fddae43fa61da7f4ae60fe89be9fbc4513f615b87ea9234fd23619fa04283f13e0c7dfe424fbfbda1f692923ea7a327d43548fa01fe1f3dcef3e7afee7c72378f88b4c1f107ef3e0edbc7c026b0f7cb729ee9c193dabc507b4dbdcf647d29eb4f0f3d674247ac2994f4ea851e9a5433d269167a13fa0f3f77e1e7c7ef3ce275679aa0acf2d7449e4f2ef3c9b9d27928674f24ddb9e46965 q 6 0 48
private def hit5Block18 (q : ℕ) : Bool := packedDemand 0x4944ec090b818d201239a3ebf5147306e68e375d91a5e32233574245c36c88b375cd16643b22a89b0452a8aa89a4bd911b5c3222da864458b12885819d10600121f5ae043d61d2875ad690ea226a1c2489434de9a8600ddd0baebd216c58642aafe684d236906614ca0c9b68416baee82d541905929fa09efe441285e682263f1039742a06219940c1938816bb4902038aa036118403f5428056a2900a8ffa012252 q 6 0 48
private def hit5Block19 (q : ℕ) : Bool := packedDemand 0x4ff477c9d0eebd31226a2603f4d4ac78c09535cf92620f224ad451 q 6 0 8
private def hit5 (q : ℕ) : Bool := (if q < 25567446 then (if q < 23073864 then (if q < 21820369 then (if q < 21434929 then hit5Block0 q else hit5Block1 q) else (if q < 22303241 then hit5Block2 q else (if q < 22677419 then hit5Block3 q else hit5Block4 q))) else (if q < 23973387 then (if q < 23496121 then hit5Block5 q else hit5Block6 q) else (if q < 24519867 then hit5Block7 q else (if q < 24967482 then hit5Block8 q else hit5Block9 q)))) else (if q < 29137314 then (if q < 26892890 then (if q < 26236781 then hit5Block10 q else hit5Block11 q) else (if q < 27493624 then hit5Block12 q else (if q < 28283505 then hit5Block13 q else hit5Block14 q))) else (if q < 31746405 then (if q < 30398136 then hit5Block15 q else hit5Block16 q) else (if q < 33628754 then hit5Block17 q else (if q < 38458449 then hit5Block18 q else hit5Block19 q)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 144333890 21098794 hit5) (upCost.drop 0) 5 49481582 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan hit5 (downCost.drop 22) 3 41919422 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan hit5 (downCost.drop 22) 2 28297163 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan hit5 (downCost.drop 21) 3 41919422 0 = false := by
  change scan hit5 (13622259 :: downCost.drop 22) 3 41919422 0 = false
  exact scan_reassemble hit5 13622259 (downCost.drop 22) 3 41919422 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan hit5 (downCost.drop 21) 2 28332540 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan hit5 (downCost.drop 20) 3 41919422 0 = false := by
  change scan hit5 (13586882 :: downCost.drop 21) 3 41919422 0 = false
  exact scan_reassemble hit5 13586882 (downCost.drop 21) 3 41919422 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan hit5 (downCost.drop 20) 2 28409743 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan hit5 (downCost.drop 19) 3 41919422 0 = false := by
  change scan hit5 (13509679 :: downCost.drop 20) 3 41919422 0 = false
  exact scan_reassemble hit5 13509679 (downCost.drop 20) 3 41919422 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan hit5 (downCost.drop 19) 2 28451737 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan hit5 (downCost.drop 18) 3 41919422 0 = false := by
  change scan hit5 (13467685 :: downCost.drop 19) 3 41919422 0 = false
  exact scan_reassemble hit5 13467685 (downCost.drop 19) 3 41919422 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan hit5 (downCost.drop 18) 2 28542942 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan hit5 (downCost.drop 17) 3 41919422 0 = false := by
  change scan hit5 (13376480 :: downCost.drop 18) 3 41919422 0 = false
  exact scan_reassemble hit5 13376480 (downCost.drop 18) 3 41919422 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan hit5 (downCost.drop 17) 2 28947514 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan hit5 (downCost.drop 16) 3 41919422 0 = false := by
  change scan hit5 (12971908 :: downCost.drop 17) 3 41919422 0 = false
  exact scan_reassemble hit5 12971908 (downCost.drop 17) 3 41919422 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan hit5 (downCost.drop 16) 2 29090661 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan hit5 (downCost.drop 15) 3 41919422 0 = false := by
  change scan hit5 (12828761 :: downCost.drop 16) 3 41919422 0 = false
  exact scan_reassemble hit5 12828761 (downCost.drop 16) 3 41919422 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan hit5 (downCost.drop 15) 2 29331392 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan hit5 (downCost.drop 14) 3 41919422 0 = false := by
  change scan hit5 (12588030 :: downCost.drop 15) 3 41919422 0 = false
  exact scan_reassemble hit5 12588030 (downCost.drop 15) 3 41919422 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan hit5 (downCost.drop 14) 2 29418999 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan hit5 (downCost.drop 13) 3 41919422 0 = false := by
  change scan hit5 (12500423 :: downCost.drop 14) 3 41919422 0 = false
  exact scan_reassemble hit5 12500423 (downCost.drop 14) 3 41919422 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan hit5 (downCost.drop 13) 2 29917263 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan hit5 (downCost.drop 12) 3 41919422 0 = false := by
  change scan hit5 (12002159 :: downCost.drop 13) 3 41919422 0 = false
  exact scan_reassemble hit5 12002159 (downCost.drop 13) 3 41919422 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan hit5 (downCost.drop 12) 2 30029768 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan hit5 (downCost.drop 11) 3 41919422 0 = false := by
  change scan hit5 (11889654 :: downCost.drop 12) 3 41919422 0 = false
  exact scan_reassemble hit5 11889654 (downCost.drop 12) 3 41919422 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan hit5 (downCost.drop 11) 2 30395133 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan hit5 (downCost.drop 10) 3 41919422 0 = false := by
  change scan hit5 (11524289 :: downCost.drop 11) 3 41919422 0 = false
  exact scan_reassemble hit5 11524289 (downCost.drop 11) 3 41919422 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan hit5 (downCost.drop 10) 2 30804877 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan hit5 (downCost.drop 9) 3 41919422 0 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 3 41919422 0 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 3 41919422 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan hit5 (downCost.drop 10) 2 31104396 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan hit5 (downCost.drop 10) 1 19989851 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan hit5 (downCost.drop 9) 2 31104396 10815026 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 31104396 10815026 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 31104396 10815026
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan hit5 (downCost.drop 8) 3 41919422 0 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 3 41919422 0 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 3 41919422 0
    (by decide) (by decide) down5Chunk26 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan hit5 (downCost.drop 10) 2 31595849 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan hit5 (downCost.drop 10) 1 20481304 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan hit5 (downCost.drop 9) 2 31595849 10323573 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 31595849 10323573 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 31595849 10323573
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan hit5 (downCost.drop 9) 1 20780823 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan hit5 (downCost.drop 8) 2 31595849 10323573 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 31595849 10323573 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 31595849 10323573
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan hit5 (downCost.drop 7) 3 41919422 0 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 3 41919422 0 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 3 41919422 0
    (by decide) (by decide) down5Chunk30 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan hit5 (downCost.drop 10) 2 32141185 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan hit5 (downCost.drop 10) 1 21026640 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan hit5 (downCost.drop 9) 2 32141185 9778237 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 32141185 9778237 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 32141185 9778237
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan hit5 (downCost.drop 9) 1 21326159 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan hit5 (downCost.drop 8) 2 32141185 9778237 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 32141185 9778237 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 32141185 9778237
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan hit5 (downCost.drop 8) 1 21817612 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan hit5 (downCost.drop 7) 2 32141185 9778237 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 32141185 9778237 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 32141185 9778237
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan hit5 (downCost.drop 6) 3 41919422 0 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 3 41919422 0 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 3 41919422 0
    (by decide) (by decide) down5Chunk36 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan hit5 (downCost.drop 10) 2 32335591 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan hit5 (downCost.drop 10) 1 21221046 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan hit5 (downCost.drop 9) 2 32335591 9583831 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 32335591 9583831 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 32335591 9583831
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan hit5 (downCost.drop 9) 1 21520565 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan hit5 (downCost.drop 8) 2 32335591 9583831 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 32335591 9583831 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 32335591 9583831
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan hit5 (downCost.drop 8) 1 22012018 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan hit5 (downCost.drop 7) 2 32335591 9583831 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 32335591 9583831 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 32335591 9583831
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan hit5 (downCost.drop 7) 1 22557354 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan hit5 (downCost.drop 6) 2 32335591 9583831 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 32335591 9583831 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 32335591 9583831
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan hit5 (downCost.drop 5) 3 41919422 0 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 3 41919422 0 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 3 41919422 0
    (by decide) (by decide) down5Chunk44 down5Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan hit5 (downCost.drop 10) 2 33408842 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan hit5 (downCost.drop 10) 1 22294297 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan hit5 (downCost.drop 9) 2 33408842 8510580 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 33408842 8510580 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 33408842 8510580
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan hit5 (downCost.drop 9) 1 22593816 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan hit5 (downCost.drop 8) 2 33408842 8510580 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 33408842 8510580 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 33408842 8510580
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan hit5 (downCost.drop 8) 1 23085269 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan hit5 (downCost.drop 7) 2 33408842 8510580 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 33408842 8510580 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 33408842 8510580
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan hit5 (downCost.drop 7) 1 23630605 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan hit5 (downCost.drop 6) 2 33408842 8510580 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 33408842 8510580 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 33408842 8510580
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan hit5 (downCost.drop 6) 1 23825011 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan hit5 (downCost.drop 5) 2 33408842 8510580 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 33408842 8510580 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 33408842 8510580
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan hit5 (downCost.drop 4) 3 41919422 0 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 3 41919422 0 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 3 41919422 0
    (by decide) (by decide) down5Chunk54 down5Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan hit5 (downCost.drop 10) 2 33644778 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan hit5 (downCost.drop 10) 1 22530233 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan hit5 (downCost.drop 9) 2 33644778 8274644 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 33644778 8274644 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 33644778 8274644
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan hit5 (downCost.drop 9) 1 22829752 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan hit5 (downCost.drop 8) 2 33644778 8274644 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 33644778 8274644 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 33644778 8274644
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan hit5 (downCost.drop 8) 1 23321205 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan hit5 (downCost.drop 7) 2 33644778 8274644 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 33644778 8274644 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 33644778 8274644
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan hit5 (downCost.drop 7) 1 23866541 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan hit5 (downCost.drop 6) 2 33644778 8274644 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 33644778 8274644 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 33644778 8274644
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan hit5 (downCost.drop 6) 1 24060947 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan hit5 (downCost.drop 5) 2 33644778 8274644 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 33644778 8274644 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 33644778 8274644
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan hit5 (downCost.drop 5) 1 25134198 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan hit5 (downCost.drop 4) 2 33644778 8274644 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 33644778 8274644 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 33644778 8274644
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan hit5 (downCost.drop 3) 3 41919422 0 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 3 41919422 0 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 3 41919422 0
    (by decide) (by decide) down5Chunk66 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan hit5 (downCost.drop 10) 2 34139155 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan hit5 (downCost.drop 10) 1 23024610 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan hit5 (downCost.drop 9) 2 34139155 7780267 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 34139155 7780267 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 34139155 7780267
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan hit5 (downCost.drop 9) 1 23324129 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan hit5 (downCost.drop 8) 2 34139155 7780267 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 34139155 7780267 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 34139155 7780267
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan hit5 (downCost.drop 8) 1 23815582 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan hit5 (downCost.drop 7) 2 34139155 7780267 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 34139155 7780267 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 34139155 7780267
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan hit5 (downCost.drop 7) 1 24360918 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan hit5 (downCost.drop 6) 2 34139155 7780267 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 34139155 7780267 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 34139155 7780267
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan hit5 (downCost.drop 6) 1 24555324 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan hit5 (downCost.drop 5) 2 34139155 7780267 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 34139155 7780267 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 34139155 7780267
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan hit5 (downCost.drop 5) 1 25628575 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan hit5 (downCost.drop 4) 2 34139155 7780267 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 34139155 7780267 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 34139155 7780267
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan hit5 (downCost.drop 4) 1 25864511 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan hit5 (downCost.drop 3) 2 34139155 7780267 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 2 34139155 7780267 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 2 34139155 7780267
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan hit5 (downCost.drop 2) 3 41919422 0 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 3 41919422 0 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 3 41919422 0
    (by decide) (by decide) down5Chunk80 down5Chunk95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan hit5 (downCost.drop 10) 2 34397908 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan hit5 (downCost.drop 10) 1 23283363 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan hit5 (downCost.drop 9) 2 34397908 7521514 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 34397908 7521514 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 34397908 7521514
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan hit5 (downCost.drop 9) 1 23582882 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan hit5 (downCost.drop 8) 2 34397908 7521514 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 34397908 7521514 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 34397908 7521514
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan hit5 (downCost.drop 8) 1 24074335 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan hit5 (downCost.drop 7) 2 34397908 7521514 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 34397908 7521514 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 34397908 7521514
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan hit5 (downCost.drop 7) 1 24619671 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan hit5 (downCost.drop 6) 2 34397908 7521514 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 34397908 7521514 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 34397908 7521514
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan hit5 (downCost.drop 6) 1 24814077 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan hit5 (downCost.drop 5) 2 34397908 7521514 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 34397908 7521514 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 34397908 7521514
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan hit5 (downCost.drop 5) 1 25887328 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan hit5 (downCost.drop 4) 2 34397908 7521514 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 34397908 7521514 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 34397908 7521514
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan hit5 (downCost.drop 4) 1 26123264 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan hit5 (downCost.drop 3) 2 34397908 7521514 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 2 34397908 7521514 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 2 34397908 7521514
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan hit5 (downCost.drop 3) 1 26617641 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan hit5 (downCost.drop 2) 2 34397908 7521514 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 2 34397908 7521514 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 2 34397908 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan hit5 (downCost.drop 1) 3 41919422 0 = false := by
  change scan hit5 (7521514 :: downCost.drop 2) 3 41919422 0 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 2) 3 41919422 0
    (by decide) (by decide) down5Chunk96 down5Chunk113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan hit5 (downCost.drop 10) 2 36122409 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan hit5 (downCost.drop 10) 1 25007864 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan hit5 (downCost.drop 9) 2 36122409 5797013 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 36122409 5797013 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 36122409 5797013
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan hit5 (downCost.drop 9) 1 25307383 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan hit5 (downCost.drop 8) 2 36122409 5797013 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 36122409 5797013 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 36122409 5797013
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan hit5 (downCost.drop 8) 1 25798836 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan hit5 (downCost.drop 7) 2 36122409 5797013 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 36122409 5797013 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 36122409 5797013
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan hit5 (downCost.drop 7) 1 26344172 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan hit5 (downCost.drop 6) 2 36122409 5797013 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 36122409 5797013 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 36122409 5797013
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan hit5 (downCost.drop 6) 1 26538578 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan hit5 (downCost.drop 5) 2 36122409 5797013 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 36122409 5797013 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 36122409 5797013
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan hit5 (downCost.drop 5) 1 27611829 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan hit5 (downCost.drop 4) 2 36122409 5797013 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 36122409 5797013 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 36122409 5797013
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan hit5 (downCost.drop 4) 1 27847765 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan hit5 (downCost.drop 3) 2 36122409 5797013 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 2 36122409 5797013 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 2 36122409 5797013
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan hit5 (downCost.drop 3) 1 28342142 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan hit5 (downCost.drop 2) 2 36122409 5797013 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 2 36122409 5797013 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 2 36122409 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan hit5 (downCost.drop 2) 1 28600895 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan hit5 (downCost.drop 1) 2 36122409 5797013 = false := by
  change scan hit5 (7521514 :: downCost.drop 2) 2 36122409 5797013 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 2) 2 36122409 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan hit5 (downCost.drop 0) 3 41919422 0 = false := by
  change scan hit5 (5797013 :: downCost.drop 1) 3 41919422 0 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 1) 3 41919422 0
    (by decide) (by decide) down5Chunk114 down5Chunk133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 144333890 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 144333890 70580376 3 5 21098794 28660954 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
