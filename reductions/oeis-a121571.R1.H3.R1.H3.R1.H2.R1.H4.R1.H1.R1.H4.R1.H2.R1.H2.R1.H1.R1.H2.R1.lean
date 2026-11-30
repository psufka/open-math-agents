import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
open Finset
open scoped Classical
def H1 : Prop := let w := (fun i : ℕ => ((((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray)[i]?.getD 0); ∀ q : ℕ, q ∈ (let d := fun n : ℕ => ((0xc170780c958780c954780cb50780cd48780cf38780cf34780d12c780d320780d31c780d518780d708780d704780d8f4780d8f0780d8ec780dadc780dad8780dad4780dad0780dacc780dcc8780dcc4780dcc0780dcbc780dcb8780dcb4780dcb0780 : ℕ) >>> (7*n)) &&& 127; (List.range 28).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))) ↔ (620756992 ≤ q ∧ q < 629145600 ∧ (fun a b q : ℕ => ∃ i j k : ℕ, a ≤ i ∧ i < b ∧ i < j ∧ j < k ∧ k < 132 ∧ w i + w j + w k = q) 0 15 q)

def H2 : Prop := let w := (fun i : ℕ => ((((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray)[i]?.getD 0); ∀ q : ℕ, q ∈ (let d := fun n : ℕ => ((0xc170f0fc560f15c958d8fc954f0fcb50f0fcd48f0fcf38f0fcf34f0fd12cf0fd320f0fd31cf0fd518f0fd708f0fd704f0fd700f1dd8f4d8fd8f0f0fd8ecf0fdadcd8fdad8f0fdad4f0fdad0f0fdaccf0fdcc8d8fdac8f15dcc4f0fdcc0f0fdcbcf0fdcb8f0fdcb4f0fdcb0f0fdcacf1b : ℕ) >>> (7*n)) &&& 127; (List.range 32).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))) ↔ (620756992 ≤ q ∧ q < 629145600 ∧ (fun a b q : ℕ => ∃ i j k : ℕ, a ≤ i ∧ i < b ∧ i < j ∧ j < k ∧ k < 132 ∧ w i + w j + w k = q) 15 30 q)

def H3 : Prop := let w := (fun i : ℕ => ((((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray)[i]?.getD 0); ∀ q : ℕ, q ∈ (let d := fun n : ℕ => ((0xbf7969fc17139ec16d6a7c3696a8c56161ec75d6a5c95529ecb5139ec9516a1cb4d6accd4959ecd456a5cf3921ecf3549ecf316acd12d49ed12969fd1256acd32119ed31d59ed51939ed3196a4d51561fd3156acd5116abd708f9ed70519ed70161ed6fd6a7d8f0f9ed8ed29ed8e961fd8e56a8d8e16aad8dd6abdad911ed8d96acdad521edad139edacd59edac961edcc521edac56a2dcc129edac16a4dcbd39edabd6a7dcb949edab96a7dcb551edab56a9dcb159edab162bdcad59edca9521dca54a2dca1424dc9d3a4 : ℕ) >>> (7*n)) &&& 127; (List.range 58).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))) ↔ (620756992 ≤ q ∧ q < 629145600 ∧ (fun a b q : ℕ => ∃ i j k : ℕ, a ≤ i ∧ i < b ∧ i < j ∧ j < k ∧ k < 132 ∧ w i + w j + w k = q) 30 45 q)

def H4 : Prop := let w := (fun i : ℕ => ((((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray)[i]?.getD 0); ∀ q : ℕ, q ∈ (let d := fun n : ℕ => ((0xbf75e3abd75fbbbf7203fbd720bfbb723c5c16d8adbf6e0c0bd6e1c1bb6e4c7b96e5cac3698adc169d35bf6a2c4bd6a345bb6a5cab96a6ccb76a74dc365ab0c165e3abf663c5bd66446bb6664bb7667cdb5668d0c361dbac16203fbf62549bd62549bb6274db7628cfb5629d2b362a53c75d82dc55dd35c35e0bfc15e2c4bf5e6ccbd5e6ccbb5e8cfb95e9d2b75ea53b55eb54b35ebd6c759a2dc559dbac35a1c1c15a3c5bd5a74dbb5a951b95aa53b55ab55c755b31c555ebbc356241c1563c6bf5674dbd567cdbb569d1b956a53b756ad4c751d35c551fbcc3522c4c1524c7bf527cdbb529d2cb4d9adc94dbb2c74df3bc54e0c0c34e446c14e549bf4e8cfbd4e8d0cb49c33c949db7c74a03ec54a241c34a548c14a64abf4a951bd4a951cd4582dcb45db7c945e3ac7460bfc5462c4c346549c1466cccd41ab0cb41ebbc941fbcc7421c1c5423c5c34264acd3dbb2cb3dfbbc93dfbec73e241c53e3c6c33e64bc13e74dcd39dbacb3a0bfc93a140c73a345c53a548cd35e3acb360bfc9361c1c7363c5c536549cf319adcd3203fcb322c2c932344c7324c7c53264acf2dcb4cd2e0c0cb2e345c92e3c6c72e549cf29db7cd2a1c1cb2a3c5c92a446d125a2dcf25ebacd262c3cb264c7c9264c8d121bb2cf21fbbcd22345d11dd34cf1dfbecd1e3c5d3197add119db8cf1a0bfd3159add115e3acf160c0d51192dd311bb2d111fbbcf12241d50dab0d30dd34d10dfbecf0e1c2d509bb2d309db7d10a03fd505c33d305db7d10603fd501db7d301ebad6fd82dd4fddbad2fdfbbd6f9ab0d4f9f3bd6f5bb2d4f5ebcd6f1bb2d6edcb3d6e9d37d8e592dd8e192dd8dd92dd8d9a2dd8d5a2dd8d1a30d8cd9b2dac572ddac17addabd7addab972d : ℕ) >>> (7*n)) &&& 127; (List.range 181).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))) ↔ (620756992 ≤ q ∧ q < 629145600 ∧ (fun a b q : ℕ => ∃ i j k : ℕ, a ≤ i ∧ i < b ∧ i < j ∧ j < k ∧ k < 132 ∧ w i + w j + w k = q) 45 132 q)

section Proof
private theorem relative_count (P : ℕ→Prop) (xs : List ℕ) (a width support missing : ℕ)
    (law : ∀ q, q∈xs ↔ a≤q ∧ q<a+width ∧ P q)
    (computed : xs.toFinset.card=support) (tally : support+missing=width) :
    ((range width).filter (fun i => ¬P (a+i))).card=missing := by
  let shift : ℕ ↪ ℕ := ⟨(a+·), by
    intro x y same
    change a+x=a+y at same
    omega⟩
  have same : ((range width).filter (fun i => P (a+i))).map shift = xs.toFinset := by
    ext q
    rw [List.mem_toFinset,law]
    constructor
    · intro h
      obtain ⟨i,hit,rfl⟩ := mem_map.mp h
      obtain ⟨bound,yes⟩ := mem_filter.mp hit
      change a≤a+i ∧ a+i<a+width ∧ P (a+i)
      exact ⟨by omega,by have := mem_range.mp bound; omega,yes⟩
    · rintro ⟨lo,hi,yes⟩
      have eq : a+(q-a)=q := by omega
      refine mem_map.mpr ⟨q-a,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
      · simpa only [eq] using yes
      · exact eq
  have known := congrArg card same
  rw [card_map,computed] at known
  have both := Finset.card_filter_add_card_filter_not (s:=range width) (fun i => P (a+i))
  rw [known,card_range] at both
  omega

private def smallCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => if x ∈ xs then smallCount xs else smallCount xs + 1

private theorem smallCount_eq (xs : List ℕ) : smallCount xs = xs.toFinset.card := by
  induction xs with
  | nil => simp [smallCount]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · have mem : x ∈ xs.toFinset := List.mem_toFinset.mpr h
      simp [smallCount, h, ih, Finset.insert_eq_of_mem mem]
    · have absent : x ∉ xs.toFinset := fun m => h (List.mem_toFinset.mp m)
      simp [smallCount, h, ih, Finset.card_insert_of_notMem absent]

private def half (k : ℕ) (b : Bool) (xs : List ℕ) : List ℕ :=
  xs.filter fun x => x.testBit k == b

private theorem half_mem (k : ℕ) (b : Bool) (xs : List ℕ) (x : ℕ) :
    x ∈ (half k b xs).toFinset ↔ x ∈ xs ∧ x.testBit k = b := by
  simp [half]

private def tally : ℕ → List ℕ → ℕ
  | 0, xs => smallCount xs
  | k + 1, xs => tally k (half k false xs) + tally k (half k true xs)

private theorem tally_eq (k : ℕ) (xs : List ℕ) : tally k xs = xs.toFinset.card := by
  induction k generalizing xs with
  | zero => exact smallCount_eq xs
  | succ k ih =>
    have disj : Disjoint (half k false xs).toFinset (half k true xs).toFinset := by
      apply Finset.disjoint_left.mpr
      intro x hl hr
      have l := ((half_mem k false xs x).mp hl).2
      have r := ((half_mem k true xs x).mp hr).2
      simp [l] at r
    have cover : (half k false xs).toFinset ∪ (half k true xs).toFinset = xs.toFinset := by
      ext x
      rw [Finset.mem_union, half_mem, half_mem, List.mem_toFinset]
      cases x.testBit k <;> simp
    change tally k (half k false xs) + tally k (half k true xs) = _
    rw [ih, ih, ← Finset.card_union_of_disjoint disj, cover]


private def ordered (w : ℕ → ℕ) (a b q : ℕ) : Prop :=
  ∃ i j k : ℕ, a ≤ i ∧ i < b ∧ i < j ∧ j < k ∧ k < 132 ∧ w i + w j + w k = q

private theorem decoded : (((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray = (#[ 10,61,119,348,543,1166,2947,3848,7809,11774,14245,20332,32877,50489,57691,83963,105882,118326,162292,197743,261426,368872,433585,468962,546165,588159,679364,1083936,1227083,1467814,1555421,2053685,2166190,2531555,2941299,3240818,3732271,4277607,4472013,5545264,5781200,6275577,6534330,8258831,10304056,11063491,11458577,12280398,13595036,14055844,16538025,18176960,19934794,21817143,22473252,24530581,25978498,26726033,30708545,37011975,38978966,39991354,42075163,50015053,53741324,60409697,61814515,64697512,69209634,75588028,80653661,85969737,89656928,95408521,103502487,107737340,116595554,128423603,130893217,143779788,146467188,154755766,160473625,169345680,181741270,188188231,191475284,198178383,219346552,234371394,242166869,258339575,266723142,279679019,307000902,311742141,356925699,373025107,401060175,418622279,436754938,442928057,461840496,494699149,515237580,536408990,543609010,565644440,588343089,603850478,611718133,660550758,703429984,712250315,730139562,757602647,785833279,795416501,854769496,875272801,906716613,949950439,1006145595,1052867449,1113536148,1163928766,1202831123,1242700611,1269825410,1325404700,1368271485,1397421386 ] : Array ℕ) := by decide +kernel

private theorem public_iff (q : ℕ) :
    (∃ i j k : ℕ, i<j ∧ j<k ∧ k<132 ∧
       ((#[ 10,61,119,348,543,1166,2947,3848,7809,11774,14245,20332,32877,50489,57691,83963,105882,118326,162292,197743,261426,368872,433585,468962,546165,588159,679364,1083936,1227083,1467814,1555421,2053685,2166190,2531555,2941299,3240818,3732271,4277607,4472013,5545264,5781200,6275577,6534330,8258831,10304056,11063491,11458577,12280398,13595036,14055844,16538025,18176960,19934794,21817143,22473252,24530581,25978498,26726033,30708545,37011975,38978966,39991354,42075163,50015053,53741324,60409697,61814515,64697512,69209634,75588028,80653661,85969737,89656928,95408521,103502487,107737340,116595554,128423603,130893217,143779788,146467188,154755766,160473625,169345680,181741270,188188231,191475284,198178383,219346552,234371394,242166869,258339575,266723142,279679019,307000902,311742141,356925699,373025107,401060175,418622279,436754938,442928057,461840496,494699149,515237580,536408990,543609010,565644440,588343089,603850478,611718133,660550758,703429984,712250315,730139562,757602647,785833279,795416501,854769496,875272801,906716613,949950439,1006145595,1052867449,1113536148,1163928766,1202831123,1242700611,1269825410,1325404700,1368271485,1397421386 ] : Array ℕ)[i]?.getD 0) + ((#[ 10,61,119,348,543,1166,2947,3848,7809,11774,14245,20332,32877,50489,57691,83963,105882,118326,162292,197743,261426,368872,433585,468962,546165,588159,679364,1083936,1227083,1467814,1555421,2053685,2166190,2531555,2941299,3240818,3732271,4277607,4472013,5545264,5781200,6275577,6534330,8258831,10304056,11063491,11458577,12280398,13595036,14055844,16538025,18176960,19934794,21817143,22473252,24530581,25978498,26726033,30708545,37011975,38978966,39991354,42075163,50015053,53741324,60409697,61814515,64697512,69209634,75588028,80653661,85969737,89656928,95408521,103502487,107737340,116595554,128423603,130893217,143779788,146467188,154755766,160473625,169345680,181741270,188188231,191475284,198178383,219346552,234371394,242166869,258339575,266723142,279679019,307000902,311742141,356925699,373025107,401060175,418622279,436754938,442928057,461840496,494699149,515237580,536408990,543609010,565644440,588343089,603850478,611718133,660550758,703429984,712250315,730139562,757602647,785833279,795416501,854769496,875272801,906716613,949950439,1006145595,1052867449,1113536148,1163928766,1202831123,1242700611,1269825410,1325404700,1368271485,1397421386 ] : Array ℕ)[j]?.getD 0) +
       ((#[ 10,61,119,348,543,1166,2947,3848,7809,11774,14245,20332,32877,50489,57691,83963,105882,118326,162292,197743,261426,368872,433585,468962,546165,588159,679364,1083936,1227083,1467814,1555421,2053685,2166190,2531555,2941299,3240818,3732271,4277607,4472013,5545264,5781200,6275577,6534330,8258831,10304056,11063491,11458577,12280398,13595036,14055844,16538025,18176960,19934794,21817143,22473252,24530581,25978498,26726033,30708545,37011975,38978966,39991354,42075163,50015053,53741324,60409697,61814515,64697512,69209634,75588028,80653661,85969737,89656928,95408521,103502487,107737340,116595554,128423603,130893217,143779788,146467188,154755766,160473625,169345680,181741270,188188231,191475284,198178383,219346552,234371394,242166869,258339575,266723142,279679019,307000902,311742141,356925699,373025107,401060175,418622279,436754938,442928057,461840496,494699149,515237580,536408990,543609010,565644440,588343089,603850478,611718133,660550758,703429984,712250315,730139562,757602647,785833279,795416501,854769496,875272801,906716613,949950439,1006145595,1052867449,1113536148,1163928766,1202831123,1242700611,1269825410,1325404700,1368271485,1397421386 ] : Array ℕ)[k]?.getD 0) = q) ↔
    ordered (fun i => (((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray[i]?.getD 0) 0 132 q := by
  rw [decoded]
  constructor
  · rintro ⟨i,j,k,ij,jk,kl,total⟩
    exact ⟨i,j,k,by omega,by omega,ij,jk,kl,total⟩
  · rintro ⟨i,j,k,_,_,ij,jk,kl,total⟩
    exact ⟨i,j,k,ij,jk,kl,total⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  dsimp only [H1] at h1
  dsimp only [H2] at h2
  dsimp only [H3] at h3
  dsimp only [H4] at h4
  let w := (fun i : ℕ => ((((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray)[i]?.getD 0)
  let xs := ((((let d := fun n : ℕ => ((0xc170780c958780c954780cb50780cd48780cf38780cf34780d12c780d320780d31c780d518780d708780d704780d8f4780d8f0780d8ec780dadc780dad8780dad4780dad0780dacc780dcc8780dcc4780dcc0780dcbc780dcb8780dcb4780dcb0780 : ℕ) >>> (7*n)) &&& 127; (List.range 28).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))) ++ (let d := fun n : ℕ => ((0xc170f0fc560f15c958d8fc954f0fcb50f0fcd48f0fcf38f0fcf34f0fd12cf0fd320f0fd31cf0fd518f0fd708f0fd704f0fd700f1dd8f4d8fd8f0f0fd8ecf0fdadcd8fdad8f0fdad4f0fdad0f0fdaccf0fdcc8d8fdac8f15dcc4f0fdcc0f0fdcbcf0fdcb8f0fdcb4f0fdcb0f0fdcacf1b : ℕ) >>> (7*n)) &&& 127; (List.range 32).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3)))))) ++ (let d := fun n : ℕ => ((0xbf7969fc17139ec16d6a7c3696a8c56161ec75d6a5c95529ecb5139ec9516a1cb4d6accd4959ecd456a5cf3921ecf3549ecf316acd12d49ed12969fd1256acd32119ed31d59ed51939ed3196a4d51561fd3156acd5116abd708f9ed70519ed70161ed6fd6a7d8f0f9ed8ed29ed8e961fd8e56a8d8e16aad8dd6abdad911ed8d96acdad521edad139edacd59edac961edcc521edac56a2dcc129edac16a4dcbd39edabd6a7dcb949edab96a7dcb551edab56a9dcb159edab162bdcad59edca9521dca54a2dca1424dc9d3a4 : ℕ) >>> (7*n)) &&& 127; (List.range 58).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3)))))) ++ (let d := fun n : ℕ => ((0xbf75e3abd75fbbbf7203fbd720bfbb723c5c16d8adbf6e0c0bd6e1c1bb6e4c7b96e5cac3698adc169d35bf6a2c4bd6a345bb6a5cab96a6ccb76a74dc365ab0c165e3abf663c5bd66446bb6664bb7667cdb5668d0c361dbac16203fbf62549bd62549bb6274db7628cfb5629d2b362a53c75d82dc55dd35c35e0bfc15e2c4bf5e6ccbd5e6ccbb5e8cfb95e9d2b75ea53b55eb54b35ebd6c759a2dc559dbac35a1c1c15a3c5bd5a74dbb5a951b95aa53b55ab55c755b31c555ebbc356241c1563c6bf5674dbd567cdbb569d1b956a53b756ad4c751d35c551fbcc3522c4c1524c7bf527cdbb529d2cb4d9adc94dbb2c74df3bc54e0c0c34e446c14e549bf4e8cfbd4e8d0cb49c33c949db7c74a03ec54a241c34a548c14a64abf4a951bd4a951cd4582dcb45db7c945e3ac7460bfc5462c4c346549c1466cccd41ab0cb41ebbc941fbcc7421c1c5423c5c34264acd3dbb2cb3dfbbc93dfbec73e241c53e3c6c33e64bc13e74dcd39dbacb3a0bfc93a140c73a345c53a548cd35e3acb360bfc9361c1c7363c5c536549cf319adcd3203fcb322c2c932344c7324c7c53264acf2dcb4cd2e0c0cb2e345c92e3c6c72e549cf29db7cd2a1c1cb2a3c5c92a446d125a2dcf25ebacd262c3cb264c7c9264c8d121bb2cf21fbbcd22345d11dd34cf1dfbecd1e3c5d3197add119db8cf1a0bfd3159add115e3acf160c0d51192dd311bb2d111fbbcf12241d50dab0d30dd34d10dfbecf0e1c2d509bb2d309db7d10a03fd505c33d305db7d10603fd501db7d301ebad6fd82dd4fddbad2fdfbbd6f9ab0d4f9f3bd6f5bb2d4f5ebcd6f1bb2d6edcb3d6e9d37d8e592dd8e192dd8dd92dd8d9a2dd8d5a2dd8d1a30d8cd9b2dac572ddac17addabd7addab972d : ℕ) >>> (7*n)) &&& 127; (List.range 181).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))))
  have cover : ∀ q, q ∈ xs ↔ (620756992≤q ∧ q<629145600 ∧ ordered w 0 132 q) := by
    intro q
    simp only [xs,w,List.mem_append,h1,h2,h3,h4,ordered]
    constructor
    · intro contained
      rcases contained with ((s|s)|s)|s <;>
        obtain ⟨l,r,i,j,k,lo,hi,ij,jk,kl,total⟩ := s <;>
        exact ⟨l,r,i,j,k,by omega,by omega,ij,jk,kl,total⟩
    · rintro ⟨l,r,i,j,k,lo,hi,ij,jk,kl,total⟩
      by_cases p : i<15
      · exact Or.inl (Or.inl (Or.inl ⟨l,r,i,j,k,lo,p,ij,jk,kl,total⟩))
      by_cases s : i<30
      · exact Or.inl (Or.inl (Or.inr ⟨l,r,i,j,k,by omega,s,ij,jk,kl,total⟩))
      by_cases t : i<45
      · exact Or.inl (Or.inr ⟨l,r,i,j,k,by omega,t,ij,jk,kl,total⟩)
      · exact Or.inr ⟨l,r,i,j,k,by omega,hi,ij,jk,kl,total⟩
  have cardinal : xs.toFinset.card = 1734 := (tally_eq 8 xs).symm.trans (by decide +kernel)
  have cnt := relative_count (ordered w 0 132) xs 620756992 8388608 1734 8386874
    cover cardinal (by decide)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2
  refine (congrArg Finset.card ?_).trans cnt
  ext i
  simp only [Finset.mem_filter]
  exact and_congr Iff.rfl (public_iff _).not

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
