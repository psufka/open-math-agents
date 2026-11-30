import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 144494007+70420259 := by decide +kernel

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

private def hit5Block0 (q : ℕ) : Bool := packedDemand 0x1846b10308cb8c610fab0c2172d18416f23082ba860e9dd8c1c8681838250306ef0460c9858c191eb182fe7e305d66c60ae270c156f61828e0e304eaf0608ae20c110ad182089e303a9f86068330c0c1b41815eba302a8206054718c0a5c818123da301ba646037348c04d7c180621230099bc600f2e8c00a4e18012c02ffad385ff5170bfd42817f9bbc2ff2ae85fc97b0bf889717ec9762fd86285fb0440bf5de3 q 6 0 48
private def hit5Block1 (q : ℕ) : Bool := packedDemand 0x188cdd631198cc62281b8c43d721887aa2310ee6c621afc0c42bca1884f2e31097f46211d08c414eb188232230f5b3461de188c3a2241870c4830e173461c25a0c37da4186f90630df13c61b5b38c3637e1868e4e30cb458618d998c316341860c1230c14b46180888c2eb72185cc7630b73686164f08c2c3fb1857e5c30ae1a8614a270c291a9184fc80309ec34612e4a8c259f0184ae343094714611e810c239aa q 6 0 48
private def hit5Block2 (q : ℕ) : Bool := packedDemand 0x18def3e31a3ddc63405b8c67d7e18cf120319e0b06328c18c64da818c991631923cc63243f8c6485318c8c9c318c54463181c0c6280718c4c043185d00630b758c60a0418c0348317c0cc62f64a0c5d38718b99463172d7862de540c5a7ab18b4528316149062a96e0c5462c18a77de314e074628a230c4e331189c21831363e86268378c4cc4918988ea3128308624eb40c49c821891bf031235b462410e8c47870 q 6 0 48
private def hit5Block3 (q : ℕ) : Bool := packedDemand 0x1931708325d46064b3d40c96477192befe32535bc649e5d0c932a91925a8432490506484d90c8fd07191b6ba32367ac64679c0c8c2991917bda322e5f8645ac40c8b033191587a3227d70644c0c0c88745191060a3220b04642ab38c80f8b18ffa9c31f8a8063ec8b8c7cd8718f9ab631efac863d8d68c79ffd18f272a31e1b9063bbcb8c76ec118ea67431d23b06396d08c723a418e419c31c33d0637e4b8c6fbbb q 6 0 48
private def hit5Block4 (q : ℕ) : Bool := packedDemand 0x1981bae32ffcb865f9ee0cbd6a8197882a32ed62c65d7690cb8e7e1970cd832e10c465c1160cb818c196fd9c32de6ec65b70e8cb5f3b196b3c632d5f0465a4fa0cb47c61967b5232ccb246590af0cb139a1960e7832b91dc656dee0cadbac195894232aeafc655bf48cab29119557a032a4ec86547120ca7745194dd74329b1206534d18ca3f0d194293232834ec65068f8ca047e193fa48327a09c64e1d30c99358 q 6 0 48
private def hit5Block5 (q : ℕ) : Bool := packedDemand 0x19e2c2233becec6777198cee5b319da85c33b4dd867679b0cea05519d3e4433a4d00673f218ce692019cb4ac3392a20671f440ce38e519c63e033881e4670eb58cdf65e19bd822336fca466daca0cda51119b2c8e336244466bf9e0cd6e5419ad7a4334c1dc668d388cd192119a1f68333c3ac6673a70ccdf25199b27e3335a686663810ccc45d199803a332ed5c6653768cca2cb198f178331b178662a590cc3875 q 6 0 48
private def hit5Block6 (q : ℕ) : Bool := packedDemand 0x1a36934346b13868c7088d189d11a2fdf4345e8dc68b9098d14d1d1a27858344ec30689a590d1336d1a2496e3447af06885518d0fd861a175d6342b8ec6849cf8d08d701a10748341eccc683b798d04b6c1a09680340d1606816420d019d81a019e234015dc6802488cfebca19fd45833f3e4067dfca8cfab8619f553033e960467d2b00cfa02c19f102233debac67bc230cf6dc319eab9233cfb70679edb8cf3033 q 6 0 48
private def hit5Block7 (q : ℕ) : Bool := packedDemand 0x1a8f464351c7046a20fd0d437471a86e32350d3486a0ecb8d4100c1a80ed6350004469f58a0d3ead01a7cf6034f896c69e78f0d3ca401a78d2634eeac869d71f8d396e61a72c8a34e4e6069c64b8d383c11a6ef3434d9574699acb0d326c11a6193e34bc1206977798d2d2251a5664034abca8694ad80d285ae1a4f62834935746925d80d22c401a424f034814cc69001d8d1e8c61a3c596347701068e0cf8d1c195 q 6 0 48
private def hit5Block8 (q : ℕ) : Bool := packedDemand 0x1ae8a0e35c75786b89508d6f3d81add47635b9b746b71090d6d9a11ad93de35b1d286b5fe80d6bb901ad53b435a96e06b432b0d66f4b1ac990c3590fac6b21350d631ea1ac459c35885346b0ffc0d6021b1abf782357db246aecac8d5b8231ab25b435606ec6abe540d578751aae8fe3557ce06aad570d53e021aa1a1e353e3846a73b20d4de991a9ba4e3531e386a5ed60d4bad61a96afc35299a86a4b4f8d48a2d q 6 0 48
private def hit5Block9 (q : ℕ) : Bool := packedDemand 0x1b5280436a41746d3f100da79e01b4b21a368dd146d14768da17db1b40ccc367b2546ce93e8d9ad9f1b355f436636286cb8580d954201b26640363f8a06c78900d8d71b1b1acc63634f846c69118d8ccd11b168cc36274906c4b168d8956f1b10260361d2086c37838d8629f1b09aea36132646c239a0d83e5e1b058d8360a0b06c11fc8d823661b045ae3602af06bf5d40d7d9151afa8da35e7a186bc1178d78116 q 6 0 48
private def hit5Block10 (q : ℕ) : Bool := packedDemand 0x1ba535c374a6906e940a0dd24e11ba27503743e306e78f00dca43b1b9463637234546e43658dc83a71b8cb2a37147246e25f18dc493e1b8904a370bcb46e0cc88dc16d01b82afe37020806e01940dbfbae1b7d76636f7c086def788dbbf981b7750236e16fc6dc0f38db7d241b6bd5836d64c46da9ee0db500a1b681e636cef046d9bcf8db2c331b64f4836c80186d86c80daf8f91b5e1ce36b6fa86d6ae90dabdd8 q 6 0 48
private def hit5Block11 (q : ℕ) : Bool := packedDemand 0x1c069ae38096ec7011728e01c6b1c01cf238000506fff570dff9b61bf3e5037e571c6fcabd0df82ce1beff2a37de06c6faa538df4fbf1be952c37d29a86f9b968df33fa1be649e37c8b046f896e8df0ffc1bdd7a037b45ac6f680d0decd751bd52ae379d2b86f2c2b8de3a341bc25f2377b6f46ef2a40dde3231bbaf6e37726686ed8960dd96851bb201e3763e106ec3570dd7a871bad204375a1286eaf5a8dd4ada q 6 0 48
private def hit5Block12 (q : ℕ) : Bool := packedDemand 0x1c6824838c1a54717f9d8e2ea3e1c5d24a38b885471707a0e2cfd81c56ea638a80447148c38e2844b1c4d4f438941887127c30e24a211c48296388bd647112e20e20bc91c3dd2a387b99470efbf0e1dc021c3aeb438735e070d3358e1a1731c3383c38667e470c4ae0e1851c1c3080638555bc70a55b0e120321c1d39438392dc7070420e0dc8e1c194fc3830af47053088e09f2d1c11e64381e8d4703a8f0e04f73 q 6 0 48
private def hit5Block13 (q : ℕ) : Bool := packedDemand 0x1cc38fc39866f4730c360e603b71cbe7d0397cc0872f3178e5e1ef1cbba023970a1472deb70e5b5f41cb25b039629cc72b73a8e556c91caab483954414729d460e4e7231c9b17e39258c07243240e4810d1c8b7f439132087224ee8e447a21c87464390d3807204a98e405331c803b238fc77871f3470e3dc911c7ae2c38ed61071da540e3b08c1c75bce38e870871c83b8e3903b1c7181038e204871bcae0e34864 q 6 0 48
private def hit5Block14 (q : ℕ) : Bool := packedDemand 0x1d2fa943a5e42874b8d60e94d831d29aae3a457287477fa8e8eebd1d191d03a31b107456ce8e891b31d119e03a1f408743bcd8e83fce1d07cb83a0e9e47413850e8225e1d030503a04b407408570e800b31cfd76c39f369073e6438e7b9d81cf2dce39df63873b59b8e764bd1ce993e39d1c447393d38e722901cda66439b18a0735bd58e690021cd102a39a1a507330840e658f61cca96c39931147322388e61d64 q 6 0 48
private def hit5Block15 (q : ℕ) : Bool := packedDemand 0x1da085a3b408a0767f650eced2b1d9d8243b394087671f08ecd7bd1d9a58a3b2f5f876439c0ec64731d8893a3b0c4cc760fe40ec0eb61d80e783afdd0475f8a30ebdd2d1d772463ae739875c4118eb13431d5ea283abab74756fbd8eacd6b1d587583aaf950755e5b0eaae651d544343aa487c753e910ea780b1d49e683a90134751c148ea35841d43eb03a845987508208ea03011d4057a3a7483874c7c38e985bb q 6 0 48
private def hit5Block16 (q : ℕ) : Bool := packedDemand 0x1e1e7ae3c3ca087876df8f0d6841e192a63c2f6cc78504e8f0832d1e09e643bfd7bc77eff70efc58c1df71c23bebf7477d7d88ef8d601dee2c43bdb03477a9f90ef4e9d1de7d363bcd0047792030ef09d11de093a3bbaf38775d1d0ee991d1dd29e23b9ea30773d410ee5f211dcac963b9289077215f0ee40191dc6fce3b820807702630edec5a1dbd2f63b6de5476db398eda4af1daf8923b5cf6076a2088ed0982 q 6 0 48
private def hit5Block17 (q : ℕ) : Bool := packedDemand 0x1e7f6203ceb31479d3358f39aff1e724e83ce00dc79bdfb8f3747d1e6c9043cd8b1c79a0c88f335291e656083cc7c8c797dab8f2fab61e576103cabed87956888f28fa11e4e2203c952e4791eb30f23aa81e453ee3c85e447909cd8f203a01e3edde3c7ba8c78de628f1b1ce1e33b583c6675078cbc30f1807b1e2ed323c5af1878ac700f14f8c1e293fc3c501d478998f8f1307a1e255283c498407892be8f0fae7 q 6 0 48
private def hit5Block18 (q : ℕ) : Bool := packedDemand 0x1ef0fae3dddb147bacaa8f7381f1ee036e3dbc0c87b74ad0f6daaa1edab643da48887b46858f667601ecc7ce3d961247b1a100f631361ec57763d899987b08d18f60e4b1ec14523d7e8b87af00d0f5b7151eb50b83d640207ac5880f585be1eacf583d59a307aa78d0f54a3c1ea743a3d458c07a7ba58f4edca1e9c2323d373987a6c780f4c3a91e97e3e3d2941c7a3ec20f452211e886743d10c287a110e8f405aa q 6 0 48
private def hit5Block19 (q : ℕ) : Bool := packedDemand 0x1f547143ea78d47d4e080fa90a41f5182a3ea18687d2aac0fa521f1f49ee43e933347d11248fa1d201f3e99c3e7959c7cf14d8f9e2911f3992a3e721e47cdf2d0f9aacd1f350503e68fd47cc8a48f97c4c1f2a3143e4dbb87c8f410f90cbe1f20f143e408ac7c80890f897de1f12f223e1f5bc7c314c8f8620e1f0b2703e134447c1dc60f83ad41f06c223dfea787bfcf00f7f76b1efde8e3df63cc7bdcb00f7b1e6 q 6 0 48
private def hit5Block20 (q : ℕ) : Bool := packedDemand 0x1fbb23e3f747147ede640fda2b71fb2af63f60c907ebdd50fd776a1fabdfc3f526e47e97058fd22101fa0b763f3f9107e79fa8fceb1f1f9bd503f303bc7e5bcd8fcb2a31f95ffc3f280087e49470fc8e1f1f8f1ea3f1cff47e2df30fc57a61f82d103f022b07dfcee0fbeb3c1f791d23eedd047dda5d8fb939e1f70cc43edb2447db1220fb52791f686c43ecb66c7d7ab78faf0ac1f5c32a3eb65c47d5a3d8faa6aa q 6 0 48
private def hit5Block21 (q : ℕ) : Bool := packedDemand 0x203b7c0406d34c80d2de10193ca203146a405e6c880a983101407320229ce4040b28808047900f31f201db9a403b11c806b20900950f2011ff04019b508024b2100492820089ea40103fc8014a9900282e2001a2c3fead247fc5160ff88ab1fec63e3fd63f87fac690ff030e1fdf4703fba1187f72030fedfd31fdbd623fb6f747f634b0feb9181fd53403fa61ac7f4a778fe87321fd00e23f95eec7f1d258fe03a3 q 6 0 48
private def hit5Block22 (q : ℕ) : Bool := packedDemand 0x20b51c4416253c82c0ea90580ef20afc5c4159a2882a550105308820a4dec414877c8290df104f958209ee92412ece8824f7e90493912090d224118844822c229044fd42089728410803481f42a103e57e2079f0440f051c81e0359039436206fe7240d7de881a7c6103410220642de40c67d481892c1030da32061a0640c14608181ff902f4e8205d56440b55ac81566a9023dc12043e52407f33480fd18901f51a q 6 0 48
private def hit5Block23 (q : ℕ) : Bool := packedDemand 0x214424e4281a2c84fe7f109f6902137f94426f96084d12d1099def21317644260f2484b3bd90967722129a2c423f4948463d1908bc0521163e8422c720844dac1088a1f21111fa421e8ec842997108069020fb81841f52c883dfda907986820ef93241ddd0483b0f59075b0720eb0c441d2c30839b07907336a20e61f041c0ef4837738906e14020d94a641b24b883154c9060b9920c0c88417b8a482e3cf105bd67 q 6 0 48
private def hit5Block24 (q : ℕ) : Bool := packedDemand 0x21ca5824393a048708e690dfd8e21bf2c4437a59c86ef7e90d824021aff364350fbc868e7110d0ff021a103e432bf0886576e10ca882218e06c431a84086344f10c6699218924643119348621d410c3e50218442c42ff47885fc0390beba9217809242ea43885c81e90b7327216ab6e42d482885879c10b05b721606f842be41885785d10ac10d214d3824297670852d7b90a4c152148fc44290fb0851a9b10a31dc q 6 0 48
private def hit5Block25 (q : ℕ) : Bool := packedDemand 0x224929e4488264890fbc912032922343ae445fe1888bd17111780c222d02244577d088ada7911367122267ca4441aa8887f22910fc27221f7ee443e6088878af110db0a2219836442fa5c8859fe910a4022211e0a44227b8882fac1105848220746c440b61887fd3f10feb7121f80a843ece8c87d5e790f943921f098443da5dc87ad3010f4d8d21e53fa43c92ac877e2290efa3621da0fc43a25f8873ad910e64fe q 6 0 48
private def hit5Block26 (q : ℕ) : Bool := packedDemand 0x22b97a245716ac8ae19b115c30622b57f645688648acc489157b0c22aec28455c2fc8ab74d1155e9f22ab1484546e188a8d7d915122522a0bfc453efcc8a7a3c914f3c12296a4a452ce2c8a582c1149f1f2285f6445090508a04bc113f10c227a96a44eea9089db4911393972271d3e44da9a089b50d9131136226113644bdb948973bf112e4a8225952044b1ce089618b112c071225663644a9830894c839128bea q 6 0 48
private def hit5Block27 (q : ℕ) : Bool := packedDemand 0x233fad6467b9788ced7e919d85823375a0466da408ccb9311979dc232d1d64659de48cac779194b7b2328e18464c7888c96751192a45232212646433548c69b591855ae230297445ff13c8bf62a117e1ea22fb08a45f19fc8bded4917b13222f5cb845eaedc8bcd411178a2522f0a5a45e0a208ba9dc1171dd122e161845c16e88b6d9b116bdc622cee8e459ae2c8b3314116611522cb9c445963b08b1f8d9162503 q 6 0 48
private def hit5Block28 (q : ℕ) : Bool := packedDemand 0x23c653e477e5808ef9fc91de4e223baf4447694d08ec79711d4dfc23a91ca474508c8e7cf611cea6b239cf2a47389008e708d91cca252398c064730d788e321b11c619123886324708e188e113311c1c0c23828de4703c688e030b11bf6ff237cee246f55508de02b91b961b237299446debe48db14691b5e4d23672bc46c6ec88d7f7211afc48235bbee46adba88d53e991a920c234c48a4696cd48d2a8e91a02a6 q 6 0 48
private def hit5Block29 (q : ℕ) : Bool := packedDemand 0x2450116489a6249134381224f2324473b8487fcf090e07d9219d6f2431628484651090889912108a7241bc4648363e8906c67120c0b32414282481e8d0903cac1206402240bf9e4816f6490285c1204d232407228480e098900c3392005d423ff30047fd1a48fe5a291fadd523f1b8847dc61c8fac8d91f1e7323e2a2447bdd988f7b5711ec9b523d6cf047acd148f510611e922823cd6364797aa48f265b91e4322 q 6 0 48
private def hit5Block30 (q : ℕ) : Bool := packedDemand 0x24e27c849bf8a8937e6c926e40824d8cb849abdf4935379126774524c8c0c49916c4930f7c926120724bb0824972e4092e1a212574f224ae49a495aad492b2bd125430c24a80ce494f12c928f4f92507c0249fe6a493b7009267c412494f924924a8492367c923c5112474e4248229e490164c91f62b9239a2d24708fc48df32491adee1234cc524693f248cd33c9199f99232fd72464b7048be29c91603792285e0 q 6 0 48
private def hit5Block31 (q : ℕ) : Bool := packedDemand 0x2579d024af0fa095da9912bb07e2575b284ae380495c34392b768c256c31e4ad71e0958ef592b0bae2560edc4aad9ec953e9092a7c45254d4504a8f004951c4412a1b5425411824a7e8dc94e995129ce3225391ba4a6c30894b0b79295c0825252464a3f254947b9e928db0325197d84a2efc4945b05928b18725161e84a186589427d2128492a2508c1e4a0b05093fe26927b9c424f243649e059893b5809273923 q 6 0 48
private def hit5Block32 (q : ℕ) : Bool := packedDemand 0x2642f184c84644990776131f05b263b0884c6b7009899cf93116d1261ff8c4c37404986d2e130c2652617f804c2c9a89854fc9307a32260d6364c1573c98244f130230825f9cfa4bde57897b6d112f5ef925e89ae4bc08f09766f412e97e625d12384b982d8970a1e12def4425bdbde4b725bc96dfcb92db73225b64de4b6746896799192cd5b325906f04b1e504963a3092c6c90258a4204b0f3249609a692bdd98 q 6 0 48
private def hit5Block33 (q : ℕ) : Bool := packedDemand 0x26ddd2c4db9be49b6c50136a74b26d228a4d9bdf49b3452936501326c2c744d78cc89ae8b7135c5c226b61024d625d09a93d39350e9b269aa604d2e5a09a48991347f6c268ed2c4d192909a30321343b752683c0a4d0665899fe679339423266c8b84ccb0409990e99331f15265ff044cbe8a8997c04132ddf02659db24cafb78995a3a1327c23264f7e64c9b4309932741325b06264982e4c8cfe49917809322c5c q 6 0 48
private def hit5Block34 (q : ℕ) : Bool := packedDemand 0x2788d624f0db989e18f713c2a742784f9e4f069e49ded9893bb0ad2770fee4ee0a889db54393b5af927697c44ecda309d8fd693b0ab027559cc4ea773c9d484793a25f527436b64e68d609cbe2593964b2272c3cc4e587709ca9679393da52723e824e469f89c8294938fb972719ab84e32fa89c57f61389dcd270b6644e05ca49bf925937ba1f26f6ab84dde4ac9bb06013750c526e311a4dc568c9b8a11136f610 q 6 0 48
private def hit5Block35 (q : ℕ) : Bool := packedDemand 0x282c75a5052d04a096e89411890281e30650250c8a039351406d182807ad6500f4fca002d913fe61f27fbd4a4ff22bc9fe43993fc44027f80944fec6509fbcae13f64de27dc7b24fb60749f5f7093e941f27d04b24f9e60c9f33c893e3e6227c39064f85ed89f033e93d971027b28d64f5e6809ebb7d93d586a27a78264f488089e8a6313d09a5279f5ea4f347189e593693cad56278fdc04f1bfe49e2ef993c4edc q 6 0 48
private def hit5Block36 (q : ℕ) : Bool := packedDemand 0x28dcbae51b06b8a35aad146b04328d0f7851a0c20a324cf146487928c29ea516163ca2bb3c1454ecf28a79645133304a264f5944afd32894b6851282f0a23c5194463a628867f25101770a1f908143cf1f286fe7050c88b8a18eb5942fe9e285c27450b4124a1676b942caf4285809a50acb64a14ca0142912e285189c509f0c4a12f0f9422b3a283f2a8507d4e0a0f337141d78c283a168506f820a0dc11141797c q 6 0 48
private def hit5Block37 (q : ℕ) : Bool := packedDemand 0x29a5b205349020a6834194d018b299fdcc5321da8a6171394bfc41297d2b652f9fa4a5e07a94b4e2e296841252cc2f8a5942c94b19a3295e4e452a0970a5380f94a4be829480b052900b0a518c194a089f293c324526d204a4d608149a072292ff8a525f124a4b6991492d4e29215fa5239b18a460e7148c07929109f2521f354a423771483f742905ef252069f0a40ab2947c5ad28f33fa51c3248a37b46146f4ee q 6 0 48
private def hit5Block38 (q : ℕ) : Bool := packedDemand 0x2a6432454ba6cca948409528a5b2a50fcc549a5b8a9336495263f32a4bd365490984a91fde152334a2a464cc5488d3ca90eb495218522a3d62e5478250a8e44d151b0882a2f3aa5458f3ca8914e950f4622a1d188542d6f0a83da114fdea329f0f8c53ddf2ca7b6b094f6abc29e6e5c53ccbb8a786ff94ee54929d8fb253aa520a7335694e36e629be9fa537d174a6e90614d934929af15a535a2c8a6a9da94d4e7d q 6 0 48
private def hit5Block39 (q : ℕ) : Bool := packedDemand 0x2b3ea005662accac9d0d95928e62b20f92563e49cac741b158e0bc2b1a1825632b18ac632b958ac352b1283c561a668ac337a957ef792af81f055e58d8abbdcd15756bc2aea2d455cc1f4ab937a95719cd2ae12e055c11e0ab2d40956552c2ac7a22558767cab05de155f6922ab690855513d8aa8e48154ede52a90a92551d788aa39861544ed52a868e054fb420a9d77e9539fe62a7231a54e09d8a9b82b953303b q 6 0 48
private def hit5Block40 (q : ℕ) : Bool := packedDemand 0x2be8a7657cb480af8b8615ed8662bd1342579d7e4af28e115e32692bbf120577bfd4aeeefa15dd17d2bb9db05773008aed8f515daa702bb4f965768b4caecebf15d85632ba48fe573f710ae65ef15c8aac2b8f26e5711538ae1b1b95c1dcb2b7c70256f8d44ade13215b9b572b7221456e3994adb35e15b3fa22b5ee9e56b55c0ad696595abf6a2b5715256a6bf4ad420f15a7b932b49ab05692f98ad17f415a1157 q 6 0 48
private def hit5Block41 (q : ℕ) : Bool := packedDemand 0x2cdece859b3b2cb33e12166595f2cc4c3e59882e0b2f6169659fb32caf576595e598b27500164c2572c90e16591fa68b228229644ed32c865aa5905110b1fbf69636ba22c677ea58c65e0b1855b162e3a92c503b8589b21cb117b296207bc2c3eb3e5870f94b0e14816194382c30b5c5857a84b0acd496131902c239265816064b010461600ea92bff2fe57fe28cafed8d95fb7712bf2f6457e1f10afc28f95f4a90 q 6 0 48
private def hit5Block42 (q : ℕ) : Bool := packedDemand 0x2dd48085ba061cb7393816da1b12dadd525b4fb88b69b3e96c726e2d864a45b08ea4b5fc4616bebdb2d78dd85ae4a60b5c44d96b618e2d6c1645ad7258b5a6e616b347d2d64acc5ac7e00b577e996aed2e2d5653e5aab528b54a9796a8af92d374f05a6df4cb4cd3196948282d28c065a382e8b451241688c8e2d0f3c45a1da20b432e99684b372d076785a0d558b4131f967e1462cf90ea59ead7cb38058966f919 q 6 0 48
private def hit5Block43 (q : ℕ) : Bool := packedDemand 0x2ecdbc25d89a58baf984175eec82eb93b25d589f4ba91439751fe22ea04e45d2c0dcba083e9740a572e7d2d45cf694cb9e12e973bd652e775805cecd18b9d1a59739d502e731c25cc4db8b97aff17268c02e49c485c7ecf8b8f62b971e4332e35c985c69b48b8cb6b9712d0b2e20f845c3b574b86f23170870e2e0b8985c1634cb814a2170290c2dfde345be8a80b7be2996f40d32de3f6c5bbe2a4b76e1e16ed3b1 q 6 0 48
private def hit5Block44 (q : ℕ) : Bool := packedDemand 0x2fb6c665f55198be8b2d97d11062fa03de5f3e3acbe447817c3e0c2f808345efbc74bdd4df97b91532f6155e5eb84ccbd659697aa8e22f513f65ea1f14bd305c17a5bc02f47ca05e8b0c4bd0e8d179e9962f245465e3ee58bc7792178df292f1ad705e29bc4bc4f4617899c92f108e85e1d574bc265397847522f05e6e5e07ea4bbfc47977da7d2ef17705ddc658bba9f517734802edf54e5db802cbb5aed97694ee q 6 0 48
private def hit5Block45 (q : ℕ) : Bool := packedDemand 0x30cca4461903e4c3199e186070730be4146165100c2c2949850424309e8526137cb0c245591848a5d308c74a6117ab4c1dccf183b4b6307668860ebd84c1cba318387b830698d860b6694c13ef49824a3f3049034607edf0c0c752981789f302e9066055b5cc09ffc1813d533026eda604a158c083e0180f8a93019518602b470bfde4517f84fd2febbe05fc95d0bf916797f055f2fcf9a45f9edf4bf1f1617ddd40 q 6 0 48
private def hit5Block46 (q : ℕ) : Bool := packedDemand 0x3239a62646ca54c8d484190f920320e75a641b0ccc82e1c190563d320a39c640d41cc7f93618f21ad31e0e2263bdc58c7710c98ea54431d1a9463797e0c6d92718d1294319b9246333720c6540398ca56231946a66320358c6194d98b3a7431656ba62bee58c5768618ac5ff31531dc627c900c4f7b5189cb333134c76624ad6cc4564c9887e6a3100d7261fc3fcc3ef29987a61b30f338e61c1370c37b1998670c0 q 6 0 48
private def hit5Block47 (q : ℕ) : Bool := packedDemand 0x3352c5a669da68cd379019a5f25334a976668354cccfaac999cca33335e666664288cca7ae1994e0733213fc662a0c4cc438a198600733016c465fa394cbcd10197841a32e85d065d010ccb884b196d60732b160e655693ccaabbc9953d6132a6684654b928ca49b519414a8327ea5a64fc95cc9e7101936ec8326d8a664d376cc9972419326ce3263e6264c6770c980e09925e42324134c6481c28c8f0a0191d8cf q 6 0 48
private def hit5Block48 (q : ℕ) : Bool := packedDemand 0x348208068ff794d1f7919a3c8163477b9268d43d0d18f079a2ec293457fe868ac374d1557b9a2a852344f14a688f858d0d7581a1870734286946844e0cd0827c9a0f316341bbd868363d0d04def1a06c3133eba7867d6998cf9b1799f313733d2cae67a1d00cf40f599e69d033c11d8677d900cef0a199d71b533aa190674a6ecce8e6499d1aa4338eaee67184bcce259499c09f7337b77866ef930cdce8b19af719 q 6 0 48
private def hit5Block49 (q : ℕ) : Bool := packedDemand 0x363ce6e6c435e4d8570d1b0870d360c42a6c17644d812a01afd81e35f755c6bd97d0d7430f1ae6b8235cb70e6b88d3cd700691adf1bb35b641a6b483f0d68b5f9acef16359dbe86b2cf28d655ac9ac7b9235882066ad18dcd54f729aa6f1e354592a6a61ad4d4af279a939c33526e3c6a21360d3fc969a7e51e34fc86069ed20cd382929a6842034cf0c86997ca0d2ef549a5a56a34ad6f0693e818d27c589a4720d q 6 0 48
private def hit5Block50 (q : ℕ) : Bool := packedDemand 0x3800e786fd84fcdf60d69bea4bf37d35406f7f074defd641bdcc7037902746f058a4ddf78e1bbea243778b406edb9a0dda0169bb22bd37513f46e8a0b4dd03881b9e003373b6166e756d8dce9c89b9c3963737b366e5a384dcace51b91a1c372082c6e32328dc61721b8b3cd37112166e1b9bcdc2b019b70b0336de1c26dab918daa4921b4a1d23693e5a6d206f4d9fc981b389a2366c2786cd6678d999489b292b9 q 6 0 48
private def hit5Block51 (q : ℕ) : Bool := packedDemand 0x3a6ce6674bb84ce962d69d202113a3bb1a7456068e89d551d0128b39fe5f073fadf8e7edc19cfc68639ee36e73b2ee8e7507c1ce33c639b81fe735950ce68b3f1cc2752397c00672ae6fce555541c96cb7392c858724d1fce3ff921c7e94938ebb3c71c9598e2f8059c5431a38a7b8a71496a8e24f059c45e7738861b270f59f8e1df091c32eac3860e0670b2edce15b5d1c258f038448ca702c4cce03bfa1c009e1 q 6 0 48
private def hit5Block52 (q : ℕ) : Bool := packedDemand 0x3d43c607a37668f4644e9e898f03cec72a79ccf38f3618b1e5de733cafb0e79559e8f2511b1e436b63c67a2878a05e8f135ba1e230283c45484787dfc0f0deb09e0c2953c02b4877e1290efb7d39de01363bad4407758238ee98709dcc0293b6f53476d6c1ceda9c69db3d973b4679276855e0ecf7359d98c9e3b2744e7633a9cec66a91d87e8d3b04eaa75c65aceb2aa91d621ce3ac256e7536668ea59469d4ad95 q 6 0 48
private def hit5Block53 (q : ℕ) : Bool := packedDemand 0x414a248828a7cd047601208e391411679481df9bd0368bf20627874097a2080ec09101cd93a033d5d4032b40803be8cffc4961fee9153fdc1147fac374fe67489fb95743f6dcce7eda5bcfd5fbc1faba233f544107e54b70fc4cb39f833183efaa9c7de4accfb16c89f587943eb0c7e7d08474f965d21f29bdd3e3250e7c5ade8f8b3411ef57693dd4a467ba59e8f702b49ed98373da4ae07b0aa90f576599eac582 q 6 0 48
private def hit5Block54 (q : ℕ) : Bool := packedDemand 0x13e9924a71ca3a4bfa6be977376129e575a5265c9493a0de9218b7123daf5a406eee47b65fc8f137711b88ff2366c0146495de8c3973515d4f7a2a6bfe454ae028a060ed1371702242181441f422881a445102a0a21eeef243c9d1a873a5ad0e1fba21af9e5435a5b0866cc510bfeec2159202429d80a851504509733f210d765 q 6 0 38
private def hit5 (q : ℕ) : Bool := (if q < 18228483 then (if q < 14895204 then (if q < 13578291 then (if q < 13040571 then (if q < 12728746 then hit5Block0 q else (if q < 12875888 then hit5Block1 q else hit5Block2 q)) else (if q < 13210456 then hit5Block3 q else (if q < 13383797 then hit5Block4 q else hit5Block5 q))) else (if q < 14123286 then (if q < 13746581 then hit5Block6 q else (if q < 13929005 then hit5Block7 q else hit5Block8 q)) else (if q < 14502618 then (if q < 14335448 then hit5Block9 q else hit5Block10 q) else (if q < 14700403 then hit5Block11 q else hit5Block12 q)))) else (if q < 16426666 then (if q < 15534466 then (if q < 15080804 then hit5Block13 q else (if q < 15304123 then hit5Block14 q else hit5Block15 q)) else (if q < 15992234 then (if q < 15792871 then hit5Block16 q else hit5Block17 q) else (if q < 16232934 then hit5Block18 q else hit5Block19 q))) else (if q < 17153383 then (if q < 16647075 then hit5Block20 q else (if q < 16905498 then hit5Block21 q else hit5Block22 q)) else (if q < 17720574 then (if q < 17445340 then hit5Block23 q else hit5Block24 q) else (if q < 17992682 then hit5Block25 q else hit5Block26 q))))) else (if q < 23022224 then (if q < 20379152 then (if q < 19039712 then (if q < 18481830 then hit5Block27 q else (if q < 18760482 then hit5Block28 q else hit5Block29 q)) else (if q < 19651992 then (if q < 19347747 then hit5Block30 q else hit5Block31 q) else (if q < 20065372 then hit5Block32 q else hit5Block33 q))) else (if q < 21427438 then (if q < 20729564 then hit5Block34 q else (if q < 21068156 then hit5Block35 q else hit5Block36 q)) else (if q < 22229051 then (if q < 21843581 then hit5Block37 q else hit5Block38 q) else (if q < 22679895 then hit5Block39 q else hit5Block40 q)))) else (if q < 26933017 then (if q < 24548590 then (if q < 23525657 then hit5Block41 q else (if q < 24040369 then hit5Block42 q else hit5Block43 q)) else (if q < 25587904 then (if q < 25025856 then hit5Block44 q else hit5Block45 q) else (if q < 26335439 then hit5Block46 q else hit5Block47 q))) else (if q < 29362657 then (if q < 27554317 then hit5Block48 q else (if q < 28480185 then hit5Block49 q else hit5Block50 q)) else (if q < 32163202 then (if q < 30715285 then hit5Block51 q else hit5Block52 q) else (if q < 34658149 then hit5Block53 q else hit5Block54 q))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 144494007 12541154 hit5) (upCost.drop 0) 5 57879105 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan hit5 (downCost.drop 23) 3 41759305 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan hit5 (downCost.drop 23) 2 28172423 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan hit5 (downCost.drop 22) 3 41759305 0 = false := by
  change scan hit5 (13586882 :: downCost.drop 23) 3 41759305 0 = false
  exact scan_reassemble hit5 13586882 (downCost.drop 23) 3 41759305 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan hit5 (downCost.drop 22) 2 28249626 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan hit5 (downCost.drop 21) 3 41759305 0 = false := by
  change scan hit5 (13509679 :: downCost.drop 22) 3 41759305 0 = false
  exact scan_reassemble hit5 13509679 (downCost.drop 22) 3 41759305 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan hit5 (downCost.drop 21) 2 28291620 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan hit5 (downCost.drop 20) 3 41759305 0 = false := by
  change scan hit5 (13467685 :: downCost.drop 21) 3 41759305 0 = false
  exact scan_reassemble hit5 13467685 (downCost.drop 21) 3 41759305 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan hit5 (downCost.drop 20) 2 28382825 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan hit5 (downCost.drop 19) 3 41759305 0 = false := by
  change scan hit5 (13376480 :: downCost.drop 20) 3 41759305 0 = false
  exact scan_reassemble hit5 13376480 (downCost.drop 20) 3 41759305 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan hit5 (downCost.drop 19) 2 28787397 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan hit5 (downCost.drop 18) 3 41759305 0 = false := by
  change scan hit5 (12971908 :: downCost.drop 19) 3 41759305 0 = false
  exact scan_reassemble hit5 12971908 (downCost.drop 19) 3 41759305 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan hit5 (downCost.drop 18) 2 28930544 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan hit5 (downCost.drop 17) 3 41759305 0 = false := by
  change scan hit5 (12828761 :: downCost.drop 18) 3 41759305 0 = false
  exact scan_reassemble hit5 12828761 (downCost.drop 18) 3 41759305 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan hit5 (downCost.drop 17) 2 29171275 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan hit5 (downCost.drop 16) 3 41759305 0 = false := by
  change scan hit5 (12588030 :: downCost.drop 17) 3 41759305 0 = false
  exact scan_reassemble hit5 12588030 (downCost.drop 17) 3 41759305 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan hit5 (downCost.drop 16) 2 29258882 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan hit5 (downCost.drop 15) 3 41759305 0 = false := by
  change scan hit5 (12500423 :: downCost.drop 16) 3 41759305 0 = false
  exact scan_reassemble hit5 12500423 (downCost.drop 16) 3 41759305 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan hit5 (downCost.drop 15) 2 29757146 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan hit5 (downCost.drop 14) 3 41759305 0 = false := by
  change scan hit5 (12002159 :: downCost.drop 15) 3 41759305 0 = false
  exact scan_reassemble hit5 12002159 (downCost.drop 15) 3 41759305 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan hit5 (downCost.drop 14) 2 29869651 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan hit5 (downCost.drop 13) 3 41759305 0 = false := by
  change scan hit5 (11889654 :: downCost.drop 14) 3 41759305 0 = false
  exact scan_reassemble hit5 11889654 (downCost.drop 14) 3 41759305 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan hit5 (downCost.drop 13) 2 30235016 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan hit5 (downCost.drop 12) 3 41759305 0 = false := by
  change scan hit5 (11524289 :: downCost.drop 13) 3 41759305 0 = false
  exact scan_reassemble hit5 11524289 (downCost.drop 13) 3 41759305 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan hit5 (downCost.drop 12) 2 30644760 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan hit5 (downCost.drop 11) 3 41759305 0 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 3 41759305 0 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 3 41759305 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan hit5 (downCost.drop 12) 2 30944279 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan hit5 (downCost.drop 12) 1 19829734 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan hit5 (downCost.drop 11) 2 30944279 10815026 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 30944279 10815026 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 30944279 10815026
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan hit5 (downCost.drop 10) 3 41759305 0 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 3 41759305 0 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 3 41759305 0
    (by decide) (by decide) down5Chunk24 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan hit5 (downCost.drop 12) 2 31435732 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan hit5 (downCost.drop 12) 1 20321187 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan hit5 (downCost.drop 11) 2 31435732 10323573 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 31435732 10323573 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 31435732 10323573
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan hit5 (downCost.drop 11) 1 20620706 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan hit5 (downCost.drop 10) 2 31435732 10323573 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 31435732 10323573 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 31435732 10323573
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan hit5 (downCost.drop 9) 3 41759305 0 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 3 41759305 0 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 3 41759305 0
    (by decide) (by decide) down5Chunk28 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan hit5 (downCost.drop 12) 2 31981068 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan hit5 (downCost.drop 12) 1 20866523 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan hit5 (downCost.drop 11) 2 31981068 9778237 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 31981068 9778237 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 31981068 9778237
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan hit5 (downCost.drop 11) 1 21166042 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan hit5 (downCost.drop 10) 2 31981068 9778237 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 31981068 9778237 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 31981068 9778237
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan hit5 (downCost.drop 10) 1 21657495 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan hit5 (downCost.drop 9) 2 31981068 9778237 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 31981068 9778237 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 31981068 9778237
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan hit5 (downCost.drop 8) 3 41759305 0 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 3 41759305 0 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 3 41759305 0
    (by decide) (by decide) down5Chunk34 down5Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan hit5 (downCost.drop 12) 2 32175474 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan hit5 (downCost.drop 12) 1 21060929 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan hit5 (downCost.drop 11) 2 32175474 9583831 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 32175474 9583831 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 32175474 9583831
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan hit5 (downCost.drop 11) 1 21360448 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan hit5 (downCost.drop 10) 2 32175474 9583831 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 32175474 9583831 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 32175474 9583831
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan hit5 (downCost.drop 10) 1 21851901 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan hit5 (downCost.drop 9) 2 32175474 9583831 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 32175474 9583831 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 32175474 9583831
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan hit5 (downCost.drop 9) 1 22397237 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan hit5 (downCost.drop 8) 2 32175474 9583831 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 32175474 9583831 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 32175474 9583831
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan hit5 (downCost.drop 7) 3 41759305 0 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 3 41759305 0 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 3 41759305 0
    (by decide) (by decide) down5Chunk42 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan hit5 (downCost.drop 12) 2 33248725 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan hit5 (downCost.drop 12) 1 22134180 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan hit5 (downCost.drop 11) 2 33248725 8510580 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 33248725 8510580 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 33248725 8510580
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan hit5 (downCost.drop 11) 1 22433699 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan hit5 (downCost.drop 10) 2 33248725 8510580 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 33248725 8510580 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 33248725 8510580
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan hit5 (downCost.drop 10) 1 22925152 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan hit5 (downCost.drop 9) 2 33248725 8510580 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 33248725 8510580 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 33248725 8510580
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan hit5 (downCost.drop 9) 1 23470488 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan hit5 (downCost.drop 8) 2 33248725 8510580 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 33248725 8510580 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 33248725 8510580
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan hit5 (downCost.drop 8) 1 23664894 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan hit5 (downCost.drop 7) 2 33248725 8510580 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 33248725 8510580 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 33248725 8510580
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan hit5 (downCost.drop 6) 3 41759305 0 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 3 41759305 0 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 3 41759305 0
    (by decide) (by decide) down5Chunk52 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan hit5 (downCost.drop 12) 2 33484661 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan hit5 (downCost.drop 12) 1 22370116 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan hit5 (downCost.drop 11) 2 33484661 8274644 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 33484661 8274644 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 33484661 8274644
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan hit5 (downCost.drop 11) 1 22669635 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan hit5 (downCost.drop 10) 2 33484661 8274644 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 33484661 8274644 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 33484661 8274644
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan hit5 (downCost.drop 10) 1 23161088 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan hit5 (downCost.drop 9) 2 33484661 8274644 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 33484661 8274644 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 33484661 8274644
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan hit5 (downCost.drop 9) 1 23706424 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan hit5 (downCost.drop 8) 2 33484661 8274644 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 33484661 8274644 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 33484661 8274644
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan hit5 (downCost.drop 8) 1 23900830 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan hit5 (downCost.drop 7) 2 33484661 8274644 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 33484661 8274644 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 33484661 8274644
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan hit5 (downCost.drop 7) 1 24974081 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan hit5 (downCost.drop 6) 2 33484661 8274644 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 2 33484661 8274644 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 2 33484661 8274644
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan hit5 (downCost.drop 5) 3 41759305 0 = false := by
  change scan hit5 (8274644 :: downCost.drop 6) 3 41759305 0 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 6) 3 41759305 0
    (by decide) (by decide) down5Chunk64 down5Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan hit5 (downCost.drop 12) 2 33979038 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan hit5 (downCost.drop 12) 1 22864493 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan hit5 (downCost.drop 11) 2 33979038 7780267 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 33979038 7780267 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 33979038 7780267
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan hit5 (downCost.drop 11) 1 23164012 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan hit5 (downCost.drop 10) 2 33979038 7780267 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 33979038 7780267 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 33979038 7780267
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan hit5 (downCost.drop 10) 1 23655465 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan hit5 (downCost.drop 9) 2 33979038 7780267 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 33979038 7780267 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 33979038 7780267
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan hit5 (downCost.drop 9) 1 24200801 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan hit5 (downCost.drop 8) 2 33979038 7780267 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 33979038 7780267 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 33979038 7780267
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan hit5 (downCost.drop 8) 1 24395207 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan hit5 (downCost.drop 7) 2 33979038 7780267 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 33979038 7780267 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 33979038 7780267
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan hit5 (downCost.drop 7) 1 25468458 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan hit5 (downCost.drop 6) 2 33979038 7780267 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 2 33979038 7780267 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 2 33979038 7780267
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan hit5 (downCost.drop 6) 1 25704394 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan hit5 (downCost.drop 5) 2 33979038 7780267 = false := by
  change scan hit5 (8274644 :: downCost.drop 6) 2 33979038 7780267 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 6) 2 33979038 7780267
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan hit5 (downCost.drop 4) 3 41759305 0 = false := by
  change scan hit5 (7780267 :: downCost.drop 5) 3 41759305 0 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 5) 3 41759305 0
    (by decide) (by decide) down5Chunk78 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan hit5 (downCost.drop 12) 2 34237791 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan hit5 (downCost.drop 12) 1 23123246 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan hit5 (downCost.drop 11) 2 34237791 7521514 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 34237791 7521514 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 34237791 7521514
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan hit5 (downCost.drop 11) 1 23422765 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan hit5 (downCost.drop 10) 2 34237791 7521514 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 34237791 7521514 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 34237791 7521514
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan hit5 (downCost.drop 10) 1 23914218 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan hit5 (downCost.drop 9) 2 34237791 7521514 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 34237791 7521514 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 34237791 7521514
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan hit5 (downCost.drop 9) 1 24459554 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan hit5 (downCost.drop 8) 2 34237791 7521514 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 34237791 7521514 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 34237791 7521514
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan hit5 (downCost.drop 8) 1 24653960 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan hit5 (downCost.drop 7) 2 34237791 7521514 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 34237791 7521514 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 34237791 7521514
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan hit5 (downCost.drop 7) 1 25727211 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan hit5 (downCost.drop 6) 2 34237791 7521514 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 2 34237791 7521514 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 2 34237791 7521514
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan hit5 (downCost.drop 6) 1 25963147 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan hit5 (downCost.drop 5) 2 34237791 7521514 = false := by
  change scan hit5 (8274644 :: downCost.drop 6) 2 34237791 7521514 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 6) 2 34237791 7521514
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan hit5 (downCost.drop 5) 1 26457524 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan hit5 (downCost.drop 4) 2 34237791 7521514 = false := by
  change scan hit5 (7780267 :: downCost.drop 5) 2 34237791 7521514 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 5) 2 34237791 7521514
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan hit5 (downCost.drop 3) 3 41759305 0 = false := by
  change scan hit5 (7521514 :: downCost.drop 4) 3 41759305 0 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 4) 3 41759305 0
    (by decide) (by decide) down5Chunk94 down5Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan hit5 (downCost.drop 12) 2 35962292 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan hit5 (downCost.drop 12) 1 24847747 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan hit5 (downCost.drop 11) 2 35962292 5797013 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 35962292 5797013 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 35962292 5797013
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan hit5 (downCost.drop 11) 1 25147266 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan hit5 (downCost.drop 10) 2 35962292 5797013 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 35962292 5797013 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 35962292 5797013
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan hit5 (downCost.drop 10) 1 25638719 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan hit5 (downCost.drop 9) 2 35962292 5797013 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 35962292 5797013 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 35962292 5797013
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan hit5 (downCost.drop 9) 1 26184055 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan hit5 (downCost.drop 8) 2 35962292 5797013 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 35962292 5797013 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 35962292 5797013
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan hit5 (downCost.drop 8) 1 26378461 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan hit5 (downCost.drop 7) 2 35962292 5797013 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 35962292 5797013 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 35962292 5797013
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan hit5 (downCost.drop 7) 1 27451712 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan hit5 (downCost.drop 6) 2 35962292 5797013 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 2 35962292 5797013 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 2 35962292 5797013
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan hit5 (downCost.drop 6) 1 27687648 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan hit5 (downCost.drop 5) 2 35962292 5797013 = false := by
  change scan hit5 (8274644 :: downCost.drop 6) 2 35962292 5797013 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 6) 2 35962292 5797013
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan hit5 (downCost.drop 5) 1 28182025 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan hit5 (downCost.drop 4) 2 35962292 5797013 = false := by
  change scan hit5 (7780267 :: downCost.drop 5) 2 35962292 5797013 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 5) 2 35962292 5797013
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan hit5 (downCost.drop 4) 1 28440778 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan hit5 (downCost.drop 3) 2 35962292 5797013 = false := by
  change scan hit5 (7521514 :: downCost.drop 4) 2 35962292 5797013 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 4) 2 35962292 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan hit5 (downCost.drop 2) 3 41759305 0 = false := by
  change scan hit5 (5797013 :: downCost.drop 3) 3 41759305 0 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 3) 3 41759305 0
    (by decide) (by decide) down5Chunk112 down5Chunk131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan hit5 (downCost.drop 12) 2 38007517 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan hit5 (downCost.drop 12) 1 26892972 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan hit5 (downCost.drop 11) 2 38007517 3751788 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 38007517 3751788 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 38007517 3751788
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan hit5 (downCost.drop 11) 1 27192491 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan hit5 (downCost.drop 10) 2 38007517 3751788 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 38007517 3751788 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 38007517 3751788
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan hit5 (downCost.drop 10) 1 27683944 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan hit5 (downCost.drop 9) 2 38007517 3751788 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 38007517 3751788 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 38007517 3751788
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan hit5 (downCost.drop 9) 1 28229280 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan hit5 (downCost.drop 8) 2 38007517 3751788 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 38007517 3751788 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 38007517 3751788
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan hit5 (downCost.drop 8) 1 28423686 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan hit5 (downCost.drop 7) 2 38007517 3751788 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 38007517 3751788 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 38007517 3751788
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan hit5 (downCost.drop 7) 1 29496937 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan hit5 (downCost.drop 6) 2 38007517 3751788 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 2 38007517 3751788 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 2 38007517 3751788
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan hit5 (downCost.drop 6) 1 29732873 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan hit5 (downCost.drop 5) 2 38007517 3751788 = false := by
  change scan hit5 (8274644 :: downCost.drop 6) 2 38007517 3751788 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 6) 2 38007517 3751788
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan hit5 (downCost.drop 5) 1 30227250 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan hit5 (downCost.drop 4) 2 38007517 3751788 = false := by
  change scan hit5 (7780267 :: downCost.drop 5) 2 38007517 3751788 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 5) 2 38007517 3751788
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan hit5 (downCost.drop 4) 1 30486003 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan hit5 (downCost.drop 3) 2 38007517 3751788 = false := by
  change scan hit5 (7521514 :: downCost.drop 4) 2 38007517 3751788 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 4) 2 38007517 3751788
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan hit5 (downCost.drop 3) 1 32210504 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan hit5 (downCost.drop 2) 2 38007517 3751788 = false := by
  change scan hit5 (5797013 :: downCost.drop 3) 2 38007517 3751788 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 3) 2 38007517 3751788
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan hit5 (downCost.drop 1) 3 41759305 0 = false := by
  change scan hit5 (3751788 :: downCost.drop 2) 3 41759305 0 = false
  exact scan_reassemble hit5 3751788 (downCost.drop 2) 3 41759305 0
    (by decide) (by decide) down5Chunk132 down5Chunk153

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan hit5 (downCost.drop 12) 2 38766952 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan hit5 (downCost.drop 12) 1 27652407 14106898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan hit5 (downCost.drop 11) 2 38766952 2992353 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 38766952 2992353 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 38766952 2992353
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan hit5 (downCost.drop 11) 1 27951926 13807379 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan hit5 (downCost.drop 10) 2 38766952 2992353 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 38766952 2992353 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 38766952 2992353
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan hit5 (downCost.drop 10) 1 28443379 13315926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan hit5 (downCost.drop 9) 2 38766952 2992353 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 38766952 2992353 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 38766952 2992353
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan hit5 (downCost.drop 9) 1 28988715 12770590 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan hit5 (downCost.drop 8) 2 38766952 2992353 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 38766952 2992353 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 38766952 2992353
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan hit5 (downCost.drop 8) 1 29183121 12576184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan hit5 (downCost.drop 7) 2 38766952 2992353 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 38766952 2992353 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 38766952 2992353
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan hit5 (downCost.drop 7) 1 30256372 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan hit5 (downCost.drop 6) 2 38766952 2992353 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 2 38766952 2992353 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 2 38766952 2992353
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan hit5 (downCost.drop 6) 1 30492308 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan hit5 (downCost.drop 5) 2 38766952 2992353 = false := by
  change scan hit5 (8274644 :: downCost.drop 6) 2 38766952 2992353 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 6) 2 38766952 2992353
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan hit5 (downCost.drop 5) 1 30986685 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan hit5 (downCost.drop 4) 2 38766952 2992353 = false := by
  change scan hit5 (7780267 :: downCost.drop 5) 2 38766952 2992353 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 5) 2 38766952 2992353
    (by decide) (by decide) down5Chunk169 down5Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan hit5 (downCost.drop 4) 1 31245438 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan hit5 (downCost.drop 3) 2 38766952 2992353 = false := by
  change scan hit5 (7521514 :: downCost.drop 4) 2 38766952 2992353 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 4) 2 38766952 2992353
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan hit5 (downCost.drop 3) 1 32969939 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan hit5 (downCost.drop 2) 2 38766952 2992353 = false := by
  change scan hit5 (5797013 :: downCost.drop 3) 2 38766952 2992353 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 3) 2 38766952 2992353
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan hit5 (downCost.drop 2) 1 35015164 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan hit5 (downCost.drop 1) 2 38766952 2992353 = false := by
  change scan hit5 (3751788 :: downCost.drop 2) 2 38766952 2992353 = false
  exact scan_reassemble hit5 3751788 (downCost.drop 2) 2 38766952 2992353
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan hit5 (downCost.drop 0) 3 41759305 0 = false := by
  change scan hit5 (2992353 :: downCost.drop 1) 3 41759305 0 = false
  exact scan_reassemble hit5 2992353 (downCost.drop 1) 3 41759305 0
    (by decide) (by decide) down5Chunk154 down5Chunk177

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 144494007 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 144494007 70420259 3 5 12541154 28660954 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := SparseExchangePoints.answer
