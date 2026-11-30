import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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


private theorem scan_reassemble (hit : ℕ → Bool) (x : ℕ) (xs : List ℕ) (k cap acc : ℕ)
    (notZero : k ≠ 0) (enough : ¬ cap < k*x)
    (skipNoHit : scan hit xs k cap acc = false)
    (takeNoHit : scan hit xs (k-1) (cap-x) (acc+x) = false) :
    scan hit (x::xs) k cap acc = false := by
  rw [scan,if_neg notZero,if_neg enough,skipNoHit,takeNoHit] <;> rfl

def bucketHit (t : Array (List ℕ)) (q : ℕ) : Bool :=
  (t[q % 257]?.getD []).contains q

def rejectedDemand (pts : List ℕ) (base small : ℕ) (table : Array (List ℕ)) (u : ℕ) : Bool :=
  pts.any (fun q => decide (base+u+small ≤ q) && !(bucketHit table (q-base-u)))

private theorem excludes (base cap j smallA smallB : ℕ)
    (down up qs : List ℕ) (bucket : Array (List ℕ))
    (downSorted : down.Pairwise (· ≤ ·)) (upSorted : up.Pairwise (· ≤ ·))
    (upper : ∀ q ∈ qs, q ≤ base+cap)
    (floorA : ∀ a ⊆ down.toFinset, a.card=j → smallA ≤ ∑ i ∈ a,i)
    (floorB : ∀ b ⊆ up.toFinset, b.card=j → smallB ≤ ∑ i ∈ b,i)
    (high : scan (rejectedDemand qs base smallA bucket) up j (cap-smallA) 0 = false)
    (low : scan (bucketHit bucket) down j (cap-smallB) 0 = false)
    (a b : Finset ℕ) (ha : a ⊆ down.toFinset) (hb : b ⊆ up.toFinset)
    (ca : a.card=j) (cb : b.card=j) {q : ℕ} (hq : q∈qs) :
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
  have valid : bucketHit bucket (q-base-cb')=true := by
    cases bit : bucketHit bucket (q-base-cb') with
    | true => rfl
    | false =>
        have bad : rejectedDemand qs base smallA bucket cb'=true := by
          apply List.any_eq_true.mpr
          exact ⟨q,hq,by simp [bit,show base+cb'+smallA≤q by omega]⟩
        have yes := detects (rejectedDemand qs base smallA bucket) up b j (cap-smallA) 0
          upSorted hb cb hbfit (by simpa only [Nat.zero_add] using bad)
        rw [high] at yes
        contradiction
  have hitA : bucketHit bucket ca'=true := by
    rw [show ca'=q-base-cb' by omega]
    exact valid
  have yes := detects (bucketHit bucket) down a j (cap-smallB) 0
    downSorted ha ca hafit (by simpa only [Nat.zero_add] using hitA)
  rw [low] at yes
  contradiction

end SparseExchangePoints

namespace SparseExchangePoints
open Finset
private def downCost : List ℕ := [0,1314638,2136459,2531545,3290980,5336205,7060706,7319459,7813836,8049772,9123023,9317429,9862765,10354218,10653737,11063481,11428846,11541351,12039615,12127222,12367953,12511100,12915672,13006877,13048871,13126074,13161451,13226164,13333610,13397293,13432744,13476710,13489154,13511073,13537345,13544547,13562159,13574704,13580791,13583262,13587227,13591188,13592089,13593870,13594493,13594688,13594917,13594975,13595026]
private def upCost : List ℕ := [460808,2942989,4581924,6339758,8222107,8878216,10935545,12383462,13130997,17113509,23416939,25383930,26396318,28480127,36420017,40146288,46814661,48219479,51102476,55614598,61992992,67058625,72374701,76061892,81813485,89907451,94142304,103000518,114828567,117298181,130184752,132872152,141160730,146878589,155750644,168146234,174593195,177880248,184583347,205751516,220776358,228571833,244744539,253128106,266083983,293405866,298147105,343330663,359430071,387465139,405027243,423159902,429333021,448245460,481104113,501642544,522813954,530013974,552049404,574748053,590255442,598123097,646955722,689834948,698655279,716544526,744007611,772238243,781821465,841174460,861677765,893121577,936355403,992550559,1039272413,1099941112,1150333730,1189236087,1229105575,1256230374,1311809664,1354676449,1383826350]
private def queries : List ℕ := [128423605,130893219,143779790,146467190,154755768,160473627,169345682,181741272,188188233]

set_option maxRecDepth 30000 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
private theorem qBound : ∀ q ∈ queries, q ≤ 126065450+62122783 := by decide +kernel

private theorem floor (u v : Finset ℕ) (j edge ans : ℕ)
    (shape : u.card=j) (val : (∑ i ∈ u,i)=ans)
    (inside : ∀ i∈u, i≤edge) (outside : ∀ i∈v\u, edge ≤ i)
    (s : Finset ℕ) (sub : s ⊆ v) (hc : s.card=j) :
    ans ≤ ∑ i ∈ s,i := by
  rw [← val]
  exact FourthRep.minimum_sum u s id edge inside
    (fun i hi => outside i (Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩))
    (by omega)

private def table1 : Array (List ℕ) := #[[],[],[7456343],[],[],[4583343],[129791],[],[29279504],[],[],[26166723],[],[],[],[],[],[4366961,42544825],[2294000],[11374582,14771351,38698308],[19863293],[],[],[],[],[],[],[15559321],[],[],[],[4573346,49336064,52732833],[],[],[51187238],[],[],[],[],[],[],[22350560,25747329],[16883914],[],[],[19940932],[],[],[],[],[],[23472632,30149235],[15529534],[],[],[49739321],[],[],[61224,8861161],[],[],[],[],[],[],[36940474,40337243],[53900676],[],[],[],[],[33642656],[22024715],[30291892],[],[],[],[],[53244567],[],[19255805],[],[],[3306388,26186070],[],[],[3133944],[],[5928050],[],[],[],[],[45009274],[17253532],[25529961],[],[],[],[],[],[57540859],[38705844],[],[],[],[55215014],[17896302],[],[],[17294668],[],[],[],[6860215,9466195],[],[28229510],[],[13903304,29826253],[10991238],[],[],[],[],[35726465],[],[],[],[],[],[],[],[],[48991786],[],[8018278],[],[],[],[],[42819424],[8011859],[],[],[],[],[12179633],[11020307,55783025,59179794],[],[],[21277180],[],[],[245845],[],[],[],[],[11523524],[],[],[],[],[6778795],[28068419,31465188],[],[],[],[21976495],[],[],[],[],[1897347,3288231],[6508185,15308122],[44740277],[],[],[],[],[],[15819816],[],[],[5330878],[17754773],[],[],[],[36738853],[],[],[],[],[],[9492233],[25702766,43292360],[],[],[1884780],[],[],[],[],[],[],[9024247,16306856],[8836124,47453715],[],[32344687],[],[],[27195695],[7270743],[],[],[],[20468211],[],[46797606],[],[],[210191,600831,61661975],[],[],[],[],[14061982,17458751],[],[19812102],[13132416,30896770],[],[],[],[38562313],[],[],[],[],[33947369],[],[35058125],[51093898],[32258883],[11576809],[],[14800105],[],[],[],[],[],[24108394],[5273379,34402016],[],[],[]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp1 : scan (rejectedDemand queries 126065450 0 table1) upCost 1 62122783 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown1 : scan (bucketHit table1) downCost 1 61661975 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row1 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=1) (cy : y.card=1) {q : ℕ} (hq : q∈queries) :
    q ≠ 126065450 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 126065450 62122783 1 0 460808 downCost upCost queries table1 downOrder upOrder qBound
  · exact floor ([0] : List ℕ).toFinset downCost.toFinset 1 0 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([460808] : List ℕ).toFinset upCost.toFinset 1 460808 460808
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp1
  · exact checkDown1
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

private def table2 : Array (List ℕ) := #[[2924660],[14767221,19846312,23243081,28818696,32356815],[],[],[25705915],[13754388,44409862],[2985061,25574847],[3436354],[],[],[42084017],[1833192,4765305,5371311,7086015,38669516,42066285],[10913774,14310543,36518170,38237500],[3429935,19190203,19402485,22586972],[4163671],[24355391],[],[13098279,16260150],[7597709],[6438383,51201101,54597870],[15098513,32366086,35762855],[],[9532666,13319304,16695256],[6429906],[4112538,35862061,48875256,52272025],[11556544,14953313],[28516746],[50726430],[10954910,14351679,22595468],[],[6941600],[8258726],[3126437,3917226,4862986,6523206],[17480659,35070253],[8876557,21889752,25286521],[2196871,16423106,19961225],[7563546,10960315,23486495,26883264],[4651480,8048249],[14812233,27860637],[27626768],[17394571],[],[29386707,32783476],[8084749],[23011824,29688427],[15068726,16824550,34414144],[1926261,10726198,24122580],[40158353],[21323338,49278513],[18973588],[],[3864560,8400353,42652028,46048797],[],[1678520,5075289,19625344],[],[7428640],[38575499],[13172849],[23466471,36479666,39876435],[1672101,5068870,53439868],[8589257,26178851],[18317479,32156929],[13321914],[],[5839875,9236644,33181848],[4680549,8077318,21563907,52840036],[11589995,29831084],[4910309,22674663],[14937422,18334191,21120842,38710436],[2285827,19875421],[18343959],[30340206,52783759],[2416643,8845498],[15231178,18794997],[],[],[2845580,5183766,8580535,10082186,25725262],[],[2177125,4442323,11724932],[2673136,4254200,22018554,31609280,42871791],[24036776],[3354702,3835806,5467242,27762763],[8927748,25125430],[6577998,29684097],[10342535,22613771],[2688819,3778756],[15636737,19033506,44548466],[],[25069153],[4623776,15886287],[26179909],[16896042,42215682],[3565196,8968364,12365133,23380667],[2698593,23607856,38400519,41797288],[13783261,57080051],[5921889,38245036],[],[],[],[9480058,12876827],[12571769,17435494,30161363],[15230178],[2387889,21057397,26314846],[7479831,11415015,14811784,16833860],[5948369],[17944616],[33980389],[6399407,9005387,15145374,30399095,33795864],[],[],[3175859],[13442496,29365445,34322718],[10530430],[3152475,6549244,19213690,30476201],[4593989,11641186,19363008,20401288,22759777,36952602,40349371],[27676959],[6994885,14064698],[17288507,35265657,38803776],[10218181],[],[],[7337214],[],[33666609],[2684489,6081258,9967098,13363867],[2496366,4500452,5893135,29820092,41113957,44510726],[10985077,48530978],[26004929,29401698],[7557470,42965131],[12165995],[20855937,24252706],[2874419,4327754],[],[6681105,22707111],[7551051,11089170,17765773],[3146072,14128453,17525222,19356347],[8661807],[24697580,40457848,43854617],[5862565,25431316],[11718825],[10559499,21584799,42309022,55322217,58718986],[2749784],[8320260],[20816372],[],[11118993,15250525,21927128],[7307427,37962901],[13472344,16869113,19127886],[6792658,8005698,10189427,24557012,27953781],[15281369,41517214],[1669108],[11062716],[32222555,35619324],[],[21259194],[34073729],[6317987,10977397,17908430],[14594416,21271019,27607611,31004380],[6651318],[28718367,32115136],[44754140,48150909],[21515687,25919125,29315894,40861105],[5237051,8633820],[6872343,46605314],[8460347,11857116,27770299],[25420549],[2827423,13802608],[6047377,14847314,22069785],[44279469],[6960757,16148507],[17768636,21165405],[2330390,12301990,28062258,31459027],[1811765,6359123,13035726,45022460],[],[11033698,15359008],[],[32625812],[4513354,4870070,24764440],[13146499,17293965],[21413676],[1640354,2967759,18890708,25567311],[6732296,10947610],[36278045],[22939746,26336515],[45157397],[26322382],[10377589,19826965,23223734,24790920],[4279237,36787167],[9031425],[17307854,25241958,42831552],[5512840],[],[1423972,16529147,36205067,39601836],[4911206],[8431593,13178383,32358550,35755319],[13523535,16920304,38056241,49318752],[30483737],[],[],[8563439,15846048,36131058],[8375316,29060732,46992907],[1519842,2142296,9674195,10225717,17442791],[9219563,12616332,25709968,31883879],[3752917,6874953],[9072561],[26734887],[1630357,6809935,46393075],[23343003,48662643],[29827628],[14673881,44847480,48244249],[20007403],[],[5681197,10341635,21604146,46336798],[2398537,2769131,9018086],[],[],[8416452,19407571,36608324],[1346126,10544156,13940925],[27504358],[],[13601174,16997943],[],[19351294,40427350],[7246338,12671608,21592335,30435962],[5025088,20948037],[2113022,3895574],[17132874,20529643,23809477,27206246],[9189776,12586545,38101505,40769679],[],[],[11040950,26848249,43399563,46796332],[34123920],[20511659],[2521403,5918172,8893718],[17160895,34597317],[50633090],[4372577,13314378,31798075],[11116001],[],[12712744,14339297,40113570],[33997485],[2798200,6124808,47560918,50957687],[],[2278291,4884271],[13055073],[18612956,23647586],[4812571,27302898,30699667,33941208],[9321380,15684957,19081726],[6409314,23952134,27348903],[],[],[9593033,25803308],[3301417,6995535],[2142091,31144541,46904809,50301578],[12309526,31878277],[4122535,12916047,16312816],[12398964]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp2 : scan (rejectedDemand queries 126065450 1314638 table2) upCost 2 60808145 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown2 : scan (bucketHit table2) downCost 2 58718986 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row2 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=2) {q : ℕ} (hq : q∈queries) :
    q ≠ 126065450 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 126065450 62122783 2 1314638 3403797 downCost upCost queries table2 downOrder upOrder qBound
  · exact floor ([0,1314638] : List ℕ).toFinset downCost.toFinset 2 1314638 1314638
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([460808,2942989] : List ℕ).toFinset upCost.toFinset 2 2942989 3403797
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp2
  · exact checkDown2
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

private def table3 : Array (List ℕ) := #[[5984759,38383207],[3635009,7584071,19548192,23344339,26741108],[4002777,7399546,16274013,19670782],[12380978],[4304497,4910503,6625207,12693748,25195513,38208708,41605477],[9030214,18125187,36057362],[6507246,7926400,13183849,18729395,22126164],[3702863,9546529,12943298,14774423],[4079883,19840151,23236920,23894583],[4813619,10556284,13953053,35875924,39272693],[6025375,12637471,15799342,17040909,20437678,20849392],[7136901,17268098,20664867,35457530],[5977575,7443503,10840272,12407458,37727098,50740293,54137062],[18892083,24403705,31905278,35302047],[3738336,16542333],[4924392,9071858,12858496,16234448],[5969098,13191569],[6537069,10668601,17345204,35401253],[4145685,6232011,7270291,9628780,11095736,14492505,23821605,27218374],[8890420,12287189,14545962,28055938],[14717639,18114408,19975088,23371857],[4157510,4536842,8472026,10494102,13890871,22134660,25672779,36935290],[18100275],[6480792,11604858,15001627,16568813],[7797918,27640631,31037400],[3456418,4402178,6062398,8805616,12202385,23747596,27456106],[16677270,17019851,34609445],[8415749,29491805],[10656790,13326506,19500417],[7102738,8307040,10012492,10499507,16689095,23025687,26422456,27982960,31379729],[4190672,7587441],[4956276,12873932,14351425,16270701,24136443,27399829,27533212],[5301428,8698197,14061530,16420019,17458299,27165960,29834134,34009613],[16933763,21337201,24733970,36279181],[4051896,7724940,11121709,17444166],[10948749,14345518,15912704,28925899,32322668,32464018,35860787],[3878423,7275192,7623941,23188375,27908951],[9576114,20838625],[9220684,16363742,33953336],[4394225,6225350,10265390,17487861,23661772],[39697545],[7650931,11566583,20862530,27326851,30723620],[7024109,18512780],[4300167,23480334,26877103,38170968],[4645319,8042088,8453802,15120896,29178025,40440536,42191220,45587989],[21605521,23061940],[4614481,6451774,19164536,36625373,40022142],[5826237,9223006],[6967832,17912948,28043888],[9208873,20182516,38114691],[7677411,8564575,12712041],[3738116,16367353,16831752,19764122,23005663],[4608062,4749412,8146181,11426015,14822784],[8128449,11185464,13016589,16413358,25718043,28386217],[5718818,17856671,31696121],[12861106,18357822,21754591,37514859],[14464787,19091558,22488327],[5379067,8775836,21740458],[4219741,5795665,7616510,8128197,15245041,18641810,20208996,35969264,39366033,52379228],[11129187,20942732,32205243],[4449501,4777433,5377271,13370228,22213855],[12725930,14476614,17873383,20660034,38249628],[19414613],[8910767,12307536,15587370,17883151,18984139],[4364438,11947223,29879398,31623143,35019912],[8384690,10529355,12788128,16184897,27730108],[3849669,5062709,8596459,14770370,21614023],[8941611,12338380,18626142,33474317,35177456,38574225],[14639302,25901813],[4722958,8119727,9621378,12289552],[29279566],[3981515,6229494,8938788,11264124,31549134],[3793392,12714119,14919436,18316205,21557746,31148472,42410983],[5092271,5643793,23575968,27733971,31130740],[4637639,8034408,11568672,14965441,27301955],[8254658,8466940,11651427,14931261,18328030,24664622],[3708329,4490637,6117190,29223289,31891463],[9881727,13419846,22152963,25775378],[41811151],[15175929,18572698,18761079,22976136,34521347,37918116],[19494815,25245704],[3929354,11633443,40265556,43662325],[4162968,5517358,10390849,15425479,21430541,24827310],[8282679,19080791,22477560,25719101],[5759711,7462850,10859619,16435234,41754874],[4436162,8507556,11904325,15730027,19126796,22919859],[23147048,37939711,41336480],[4017768,9808749,13205518,13322453],[3834528,5461081,14825647,17581201,32026400],[5962232,9359001,13191385,25119269],[6695968,10092737,11659923,22922434,38682702,42079471],[4087419,23656170],[4693940,8090709,9019250,12416019],[4176857,12110961,29700555],[9734740,14769370,26286054,29682823],[6545114,17010411,18424682,20596589,21821451,24134708,25854038],[6806741,7019023,10203510,10954207,14350976],[5487561,15073918,18470687],[12550950,15947719,17483808,19227553,22624322],[3789307,4607852,8004621,33519581,36187755],[3876688,14684566,16925092,17352740,29938287,33335056],[19996757],[6459026,22266325,38817639,42214408],[19982624,23000061,23379393],[4037831,7434600,15929735,16883976,18451162,21847931,33861910],[4311794,30447409,33844178],[6088436,12578971,18752882,30015393],[4133181,5889005,10968096,11180378,14364865,18902200,19940480,22298969,23478599,36491794,39888563],[27216151],[6534077,13603890,16133284],[10189389,13586158,16827699,33262078,38342968],[4876172,8038043,9757373,10212006,35531646],[6838625,10235394,16696631,29415561],[10580546,31716483,35113252,42978994,46375763],[6876406,24143979,27540748],[8689799],[5097197,8473149,33205801],[5620450,9506290,12903059,14031032,29791300,33188069],[4039644,5432327,22720974,26117743,27639954,29359284,40653149,44049918],[3885959,6731206,7282728,10524269,11103033,14499802],[6276574,19370210,22766979,25544121,28940890],[3931964,15477175,42504323],[6129572,11705187,14373361,15243306],[5011109,7381934,20395129,21221384,23791898],[3866946],[17003245,20400014,42322885,45719654],[6220297,7727602,22246303,23487870,26884639,27296353],[8334123,8461338,10628362,11730892,17304965,41904491],[4441088,7817040,13667645,17064414,18895539],[8200999,11739118],[4001877,7398646,10185297,15264388,18661157,24236772,27774891,39997040,43393809],[5401757,6075097,8939876,24970508],[6590126,19638530],[19404661,21123991,41848214],[5473463,9172464,13717252,30268566,33665335],[7601167,7859452,20992923],[7241882,21164600,24561369],[],[10658185,14789717,21466320],[6846619,8602443,26192037,37502093],[13011536,16408305,18667078,34087592,37484361],[4303349,6331850,7544890,9728619,11083009,15252577,18649346,24096204,27492973,31936246],[13101231,14608279,14820561,18005048,41056406],[],[5934017,14189885,19773467,20866488],[6246787,18748552,31761747,34429921,35158516,37826690],[8516355,11678226],[11403237,20798386],[4701192,8097961,20508491,23905260,33612921,40456574],[5481959,10516589,17447622,27784162,31180931],[14133608,14171901,17568670,20810211],[4950742,5950729,6190510,8737380],[10821137,14217906,15244364,28257559,31654328],[5960497,31280137,44293332,47690101],[6974620,10371389,12445122,17956744,25458317,28855086,40400297],[4776243,8173012,10095372,12672311,23934822],[5099807,6411535,46144506],[6372986,7999539,9769755,11396308,18013544,27309491,33773812,37170581],[24959741],[10747128,13341800,44617929],[3676802,21608977],[],[6499949,6715315,10112084,12898735,15687699,19225818,30488329],[4294633,11653314,12273198,15669967,17307828,20704597],[10121852,11841182,15379301,24359909,27601450,30998219],[5898315,6378391,12574918,12741968,44561652],[3466325,17300635,21009145],[7009071,10230309,10572890,23278713],[4443698,23044844],[4209829,6650044,19463550,22860319,32165004],[4052546,24303632],[12685691,24804783,28201552,43961820],[3502825,5969768,9366537,20952868,25538519,28935288],[9973058,13796447,18429900,23387173,25106503],[6059206,6271488,9455975,10486802,12242626,29832220],[10997205,19540656],[8427463,9465743,11224394,11824232,16903323,22478938,25875707,26017057,29413826],[16741414,21461990,44696589],[14391664,25861574],[6352962,9916781,19366157,22762926,24330112],[3818429,7414630,10811399,36326359,38070104,41466873],[19235089,22631858],[15043420,16847046],[5052032],[],[8673935,16068339,22731064,33993575,35744259,39141028],[4143026,4450398,15158560,35726527],[7970785,12717575,15385749,18884547,30178412,31897742,33575181,35294511],[5561154,13062727,16247214,16459496,37595433,48857944],[4007333,21596927,30022929],[13735555,18015633,21412402],[8739990],[6758521,9920392,10155290,13317161,35670250],[4654720,28599924],[3495394,4349662,9213387,9764909,16981983,21939256,48258112],[7008071,8758755,12155524,25249160,29423097],[6414145,6830228,18092739],[6589677,6979546,8017826,8611753,10355498,10376315,13752267],[3486917,15293497],[13762035,14729640,29522303,32919072,45932267],[4905045,8613555,14495771,22882195,25758282,48201835],[4263574,6923267,22176988,25573757,29366820],[10649254,14213073,44386672,47783441],[8011921,16255710,19652479],[],[3998611,5220389,5500262,9880827,21143338],[3693553,5315737,8557278,21283147],[10991583],[11140901,12179181,14537670,17436630,27027356,28730495,32127264],[5933568,7955644,8192341,18946763,19454852,36147516],[5842591,10083348,13480117,13621467,17018236],[4345824,4620557,9066400,20543506,27043550,30581669],[25102173],[5760611,6267158,8472475,11869244,21520879,24917648],[6494347,21287010,24683779],[11054813,14451582,39966542],[6785530,10323649,21131527],[4564280,20487229,25444502,26443718],[5141760,6972885],[10335474,16672066,20068835,21597985,23348669,26745438],[8728968,10484792,12125737,12314118,13881561,28074386,31471155,40308871],[4386440,7783209,13047854,17782822,18798743,21179591],[5186482,19025932,33818595,37215364],[3943888,9201337,10580142,14983580,18380349,26387441,29925560,42938755,46335524],[12633830,16030599,33663112],[20050851],[5457364,8432910,39709039],[14485004,16700087],[9543666,13285586,16682355],[3911769,7989845,11134240,12853570,25579439],[4485651,6744424],[5212962,16475473,32235741,35632510],[6833091,10229860,12251936,17209209,39652762],[17126713,20523482,33536677],[5664000,13362692,34086915,47100110,50496879],[5646268,19839093,23235862],[4423463,10563450,11977721,15374490,25817171,29213940],[6982156,10378925,12594265],[18152148,21690267],[13828895,26842090,30238859],[8860572,8887557,15224149,18620918,29740794],[5250237,5948506,8647006,10478131,10905779,23491326,26888095],[14631766,16334905,19731674],[7059262,11994433,14781084,15819364,18177853,32370678,35767447],[9132225,13535663,16553100,16932432,25342500],[9482774,12004201,15400970],[12706583,24000448,27397217,30683733,34221852,46444001,49840770],[5902509,11848718,15386837,31417469],[8891420,12288189,12455239,13037087,15852008],[11938156,25851622],[9686323],[3742428,6372309,7139197,13048912,14306413,19385504,22782273,31896007],[3765045,29084685],[5385174,8781943,10249670],[5593602,15678796,19075565,25269522,28666291,36532033,39928802],[6403153,13293580,17697018,21093787,32638998,43949054],[21423005,24819774,25114039]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp3 : scan (rejectedDemand queries 126065450 3451097 table3) upCost 3 58671686 0 = false := by
  decide +kernel


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk0 :
    scan (bucketHit table3) (downCost.drop 32) 3 54137062 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk1 :
    scan (bucketHit table3) (downCost.drop 32) 2 40660352 13476710 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk2 :
    scan (bucketHit table3) (downCost.drop 31) 3 54137062 0 = false := by
  change scan (bucketHit table3) (13476710 :: downCost.drop 32) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 13476710 (downCost.drop 32) 3 54137062 0
    (by decide) (by decide) checkDown3chunk0 checkDown3chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk3 :
    scan (bucketHit table3) (downCost.drop 31) 2 40704318 13432744 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk4 :
    scan (bucketHit table3) (downCost.drop 30) 3 54137062 0 = false := by
  change scan (bucketHit table3) (13432744 :: downCost.drop 31) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 13432744 (downCost.drop 31) 3 54137062 0
    (by decide) (by decide) checkDown3chunk2 checkDown3chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk5 :
    scan (bucketHit table3) (downCost.drop 30) 2 40739769 13397293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk6 :
    scan (bucketHit table3) (downCost.drop 29) 3 54137062 0 = false := by
  change scan (bucketHit table3) (13397293 :: downCost.drop 30) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 13397293 (downCost.drop 30) 3 54137062 0
    (by decide) (by decide) checkDown3chunk4 checkDown3chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk7 :
    scan (bucketHit table3) (downCost.drop 29) 2 40803452 13333610 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk8 :
    scan (bucketHit table3) (downCost.drop 28) 3 54137062 0 = false := by
  change scan (bucketHit table3) (13333610 :: downCost.drop 29) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 13333610 (downCost.drop 29) 3 54137062 0
    (by decide) (by decide) checkDown3chunk6 checkDown3chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk9 :
    scan (bucketHit table3) (downCost.drop 28) 2 40910898 13226164 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk10 :
    scan (bucketHit table3) (downCost.drop 27) 3 54137062 0 = false := by
  change scan (bucketHit table3) (13226164 :: downCost.drop 28) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 13226164 (downCost.drop 28) 3 54137062 0
    (by decide) (by decide) checkDown3chunk8 checkDown3chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk11 :
    scan (bucketHit table3) (downCost.drop 27) 2 40975611 13161451 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk12 :
    scan (bucketHit table3) (downCost.drop 26) 3 54137062 0 = false := by
  change scan (bucketHit table3) (13161451 :: downCost.drop 27) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 13161451 (downCost.drop 27) 3 54137062 0
    (by decide) (by decide) checkDown3chunk10 checkDown3chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk13 :
    scan (bucketHit table3) (downCost.drop 26) 2 41010988 13126074 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk14 :
    scan (bucketHit table3) (downCost.drop 25) 3 54137062 0 = false := by
  change scan (bucketHit table3) (13126074 :: downCost.drop 26) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 13126074 (downCost.drop 26) 3 54137062 0
    (by decide) (by decide) checkDown3chunk12 checkDown3chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk15 :
    scan (bucketHit table3) (downCost.drop 25) 2 41088191 13048871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk16 :
    scan (bucketHit table3) (downCost.drop 24) 3 54137062 0 = false := by
  change scan (bucketHit table3) (13048871 :: downCost.drop 25) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 13048871 (downCost.drop 25) 3 54137062 0
    (by decide) (by decide) checkDown3chunk14 checkDown3chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk17 :
    scan (bucketHit table3) (downCost.drop 24) 2 41130185 13006877 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk18 :
    scan (bucketHit table3) (downCost.drop 23) 3 54137062 0 = false := by
  change scan (bucketHit table3) (13006877 :: downCost.drop 24) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 13006877 (downCost.drop 24) 3 54137062 0
    (by decide) (by decide) checkDown3chunk16 checkDown3chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk19 :
    scan (bucketHit table3) (downCost.drop 23) 2 41221390 12915672 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk20 :
    scan (bucketHit table3) (downCost.drop 22) 3 54137062 0 = false := by
  change scan (bucketHit table3) (12915672 :: downCost.drop 23) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 12915672 (downCost.drop 23) 3 54137062 0
    (by decide) (by decide) checkDown3chunk18 checkDown3chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk21 :
    scan (bucketHit table3) (downCost.drop 22) 2 41625962 12511100 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk22 :
    scan (bucketHit table3) (downCost.drop 21) 3 54137062 0 = false := by
  change scan (bucketHit table3) (12511100 :: downCost.drop 22) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 12511100 (downCost.drop 22) 3 54137062 0
    (by decide) (by decide) checkDown3chunk20 checkDown3chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk23 :
    scan (bucketHit table3) (downCost.drop 21) 2 41769109 12367953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk24 :
    scan (bucketHit table3) (downCost.drop 20) 3 54137062 0 = false := by
  change scan (bucketHit table3) (12367953 :: downCost.drop 21) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 12367953 (downCost.drop 21) 3 54137062 0
    (by decide) (by decide) checkDown3chunk22 checkDown3chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk25 :
    scan (bucketHit table3) (downCost.drop 20) 2 42009840 12127222 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk26 :
    scan (bucketHit table3) (downCost.drop 19) 3 54137062 0 = false := by
  change scan (bucketHit table3) (12127222 :: downCost.drop 20) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 12127222 (downCost.drop 20) 3 54137062 0
    (by decide) (by decide) checkDown3chunk24 checkDown3chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk27 :
    scan (bucketHit table3) (downCost.drop 19) 2 42097447 12039615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk28 :
    scan (bucketHit table3) (downCost.drop 18) 3 54137062 0 = false := by
  change scan (bucketHit table3) (12039615 :: downCost.drop 19) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 12039615 (downCost.drop 19) 3 54137062 0
    (by decide) (by decide) checkDown3chunk26 checkDown3chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk29 :
    scan (bucketHit table3) (downCost.drop 18) 2 42595711 11541351 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk30 :
    scan (bucketHit table3) (downCost.drop 17) 3 54137062 0 = false := by
  change scan (bucketHit table3) (11541351 :: downCost.drop 18) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 11541351 (downCost.drop 18) 3 54137062 0
    (by decide) (by decide) checkDown3chunk28 checkDown3chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk31 :
    scan (bucketHit table3) (downCost.drop 17) 2 42708216 11428846 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk32 :
    scan (bucketHit table3) (downCost.drop 16) 3 54137062 0 = false := by
  change scan (bucketHit table3) (11428846 :: downCost.drop 17) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 11428846 (downCost.drop 17) 3 54137062 0
    (by decide) (by decide) checkDown3chunk30 checkDown3chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk33 :
    scan (bucketHit table3) (downCost.drop 16) 2 43073581 11063481 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk34 :
    scan (bucketHit table3) (downCost.drop 15) 3 54137062 0 = false := by
  change scan (bucketHit table3) (11063481 :: downCost.drop 16) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 11063481 (downCost.drop 16) 3 54137062 0
    (by decide) (by decide) checkDown3chunk32 checkDown3chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk35 :
    scan (bucketHit table3) (downCost.drop 15) 2 43483325 10653737 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk36 :
    scan (bucketHit table3) (downCost.drop 14) 3 54137062 0 = false := by
  change scan (bucketHit table3) (10653737 :: downCost.drop 15) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 10653737 (downCost.drop 15) 3 54137062 0
    (by decide) (by decide) checkDown3chunk34 checkDown3chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk37 :
    scan (bucketHit table3) (downCost.drop 14) 2 43782844 10354218 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk38 :
    scan (bucketHit table3) (downCost.drop 13) 3 54137062 0 = false := by
  change scan (bucketHit table3) (10354218 :: downCost.drop 14) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 10354218 (downCost.drop 14) 3 54137062 0
    (by decide) (by decide) checkDown3chunk36 checkDown3chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk39 :
    scan (bucketHit table3) (downCost.drop 13) 2 44274297 9862765 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk40 :
    scan (bucketHit table3) (downCost.drop 12) 3 54137062 0 = false := by
  change scan (bucketHit table3) (9862765 :: downCost.drop 13) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 9862765 (downCost.drop 13) 3 54137062 0
    (by decide) (by decide) checkDown3chunk38 checkDown3chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk41 :
    scan (bucketHit table3) (downCost.drop 12) 2 44819633 9317429 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk42 :
    scan (bucketHit table3) (downCost.drop 11) 3 54137062 0 = false := by
  change scan (bucketHit table3) (9317429 :: downCost.drop 12) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 9317429 (downCost.drop 12) 3 54137062 0
    (by decide) (by decide) checkDown3chunk40 checkDown3chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk43 :
    scan (bucketHit table3) (downCost.drop 11) 2 45014039 9123023 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk44 :
    scan (bucketHit table3) (downCost.drop 10) 3 54137062 0 = false := by
  change scan (bucketHit table3) (9123023 :: downCost.drop 11) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 9123023 (downCost.drop 11) 3 54137062 0
    (by decide) (by decide) checkDown3chunk42 checkDown3chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk45 :
    scan (bucketHit table3) (downCost.drop 10) 2 46087290 8049772 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk46 :
    scan (bucketHit table3) (downCost.drop 9) 3 54137062 0 = false := by
  change scan (bucketHit table3) (8049772 :: downCost.drop 10) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 8049772 (downCost.drop 10) 3 54137062 0
    (by decide) (by decide) checkDown3chunk44 checkDown3chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk47 :
    scan (bucketHit table3) (downCost.drop 9) 2 46323226 7813836 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk48 :
    scan (bucketHit table3) (downCost.drop 8) 3 54137062 0 = false := by
  change scan (bucketHit table3) (7813836 :: downCost.drop 9) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 7813836 (downCost.drop 9) 3 54137062 0
    (by decide) (by decide) checkDown3chunk46 checkDown3chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk49 :
    scan (bucketHit table3) (downCost.drop 8) 2 46817603 7319459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk50 :
    scan (bucketHit table3) (downCost.drop 7) 3 54137062 0 = false := by
  change scan (bucketHit table3) (7319459 :: downCost.drop 8) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 7319459 (downCost.drop 8) 3 54137062 0
    (by decide) (by decide) checkDown3chunk48 checkDown3chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk51 :
    scan (bucketHit table3) (downCost.drop 8) 2 47076356 7060706 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk52 :
    scan (bucketHit table3) (downCost.drop 8) 1 39756897 14380165 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk53 :
    scan (bucketHit table3) (downCost.drop 7) 2 47076356 7060706 = false := by
  change scan (bucketHit table3) (7319459 :: downCost.drop 8) 2 47076356 7060706 = false
  exact scan_reassemble (bucketHit table3) 7319459 (downCost.drop 8) 2 47076356 7060706
    (by decide) (by decide) checkDown3chunk51 checkDown3chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk54 :
    scan (bucketHit table3) (downCost.drop 6) 3 54137062 0 = false := by
  change scan (bucketHit table3) (7060706 :: downCost.drop 7) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 7060706 (downCost.drop 7) 3 54137062 0
    (by decide) (by decide) checkDown3chunk50 checkDown3chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk55 :
    scan (bucketHit table3) (downCost.drop 8) 2 48800857 5336205 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk56 :
    scan (bucketHit table3) (downCost.drop 8) 1 41481398 12655664 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk57 :
    scan (bucketHit table3) (downCost.drop 7) 2 48800857 5336205 = false := by
  change scan (bucketHit table3) (7319459 :: downCost.drop 8) 2 48800857 5336205 = false
  exact scan_reassemble (bucketHit table3) 7319459 (downCost.drop 8) 2 48800857 5336205
    (by decide) (by decide) checkDown3chunk55 checkDown3chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk58 :
    scan (bucketHit table3) (downCost.drop 7) 1 41740151 12396911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk59 :
    scan (bucketHit table3) (downCost.drop 6) 2 48800857 5336205 = false := by
  change scan (bucketHit table3) (7060706 :: downCost.drop 7) 2 48800857 5336205 = false
  exact scan_reassemble (bucketHit table3) 7060706 (downCost.drop 7) 2 48800857 5336205
    (by decide) (by decide) checkDown3chunk57 checkDown3chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk60 :
    scan (bucketHit table3) (downCost.drop 5) 3 54137062 0 = false := by
  change scan (bucketHit table3) (5336205 :: downCost.drop 6) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 5336205 (downCost.drop 6) 3 54137062 0
    (by decide) (by decide) checkDown3chunk54 checkDown3chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk61 :
    scan (bucketHit table3) (downCost.drop 8) 2 50846082 3290980 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk62 :
    scan (bucketHit table3) (downCost.drop 8) 1 43526623 10610439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk63 :
    scan (bucketHit table3) (downCost.drop 7) 2 50846082 3290980 = false := by
  change scan (bucketHit table3) (7319459 :: downCost.drop 8) 2 50846082 3290980 = false
  exact scan_reassemble (bucketHit table3) 7319459 (downCost.drop 8) 2 50846082 3290980
    (by decide) (by decide) checkDown3chunk61 checkDown3chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk64 :
    scan (bucketHit table3) (downCost.drop 7) 1 43785376 10351686 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk65 :
    scan (bucketHit table3) (downCost.drop 6) 2 50846082 3290980 = false := by
  change scan (bucketHit table3) (7060706 :: downCost.drop 7) 2 50846082 3290980 = false
  exact scan_reassemble (bucketHit table3) 7060706 (downCost.drop 7) 2 50846082 3290980
    (by decide) (by decide) checkDown3chunk63 checkDown3chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk66 :
    scan (bucketHit table3) (downCost.drop 6) 1 45509877 8627185 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk67 :
    scan (bucketHit table3) (downCost.drop 5) 2 50846082 3290980 = false := by
  change scan (bucketHit table3) (5336205 :: downCost.drop 6) 2 50846082 3290980 = false
  exact scan_reassemble (bucketHit table3) 5336205 (downCost.drop 6) 2 50846082 3290980
    (by decide) (by decide) checkDown3chunk65 checkDown3chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk68 :
    scan (bucketHit table3) (downCost.drop 4) 3 54137062 0 = false := by
  change scan (bucketHit table3) (3290980 :: downCost.drop 5) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 3290980 (downCost.drop 5) 3 54137062 0
    (by decide) (by decide) checkDown3chunk60 checkDown3chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk69 :
    scan (bucketHit table3) (downCost.drop 8) 2 51605517 2531545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk70 :
    scan (bucketHit table3) (downCost.drop 8) 1 44286058 9851004 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk71 :
    scan (bucketHit table3) (downCost.drop 7) 2 51605517 2531545 = false := by
  change scan (bucketHit table3) (7319459 :: downCost.drop 8) 2 51605517 2531545 = false
  exact scan_reassemble (bucketHit table3) 7319459 (downCost.drop 8) 2 51605517 2531545
    (by decide) (by decide) checkDown3chunk69 checkDown3chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk72 :
    scan (bucketHit table3) (downCost.drop 7) 1 44544811 9592251 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk73 :
    scan (bucketHit table3) (downCost.drop 6) 2 51605517 2531545 = false := by
  change scan (bucketHit table3) (7060706 :: downCost.drop 7) 2 51605517 2531545 = false
  exact scan_reassemble (bucketHit table3) 7060706 (downCost.drop 7) 2 51605517 2531545
    (by decide) (by decide) checkDown3chunk71 checkDown3chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk74 :
    scan (bucketHit table3) (downCost.drop 6) 1 46269312 7867750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk75 :
    scan (bucketHit table3) (downCost.drop 5) 2 51605517 2531545 = false := by
  change scan (bucketHit table3) (5336205 :: downCost.drop 6) 2 51605517 2531545 = false
  exact scan_reassemble (bucketHit table3) 5336205 (downCost.drop 6) 2 51605517 2531545
    (by decide) (by decide) checkDown3chunk73 checkDown3chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk76 :
    scan (bucketHit table3) (downCost.drop 5) 1 48314537 5822525 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk77 :
    scan (bucketHit table3) (downCost.drop 4) 2 51605517 2531545 = false := by
  change scan (bucketHit table3) (3290980 :: downCost.drop 5) 2 51605517 2531545 = false
  exact scan_reassemble (bucketHit table3) 3290980 (downCost.drop 5) 2 51605517 2531545
    (by decide) (by decide) checkDown3chunk75 checkDown3chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk78 :
    scan (bucketHit table3) (downCost.drop 3) 3 54137062 0 = false := by
  change scan (bucketHit table3) (2531545 :: downCost.drop 4) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 2531545 (downCost.drop 4) 3 54137062 0
    (by decide) (by decide) checkDown3chunk68 checkDown3chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk79 :
    scan (bucketHit table3) (downCost.drop 8) 2 52000603 2136459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk80 :
    scan (bucketHit table3) (downCost.drop 8) 1 44681144 9455918 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk81 :
    scan (bucketHit table3) (downCost.drop 7) 2 52000603 2136459 = false := by
  change scan (bucketHit table3) (7319459 :: downCost.drop 8) 2 52000603 2136459 = false
  exact scan_reassemble (bucketHit table3) 7319459 (downCost.drop 8) 2 52000603 2136459
    (by decide) (by decide) checkDown3chunk79 checkDown3chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk82 :
    scan (bucketHit table3) (downCost.drop 7) 1 44939897 9197165 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk83 :
    scan (bucketHit table3) (downCost.drop 6) 2 52000603 2136459 = false := by
  change scan (bucketHit table3) (7060706 :: downCost.drop 7) 2 52000603 2136459 = false
  exact scan_reassemble (bucketHit table3) 7060706 (downCost.drop 7) 2 52000603 2136459
    (by decide) (by decide) checkDown3chunk81 checkDown3chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk84 :
    scan (bucketHit table3) (downCost.drop 6) 1 46664398 7472664 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk85 :
    scan (bucketHit table3) (downCost.drop 5) 2 52000603 2136459 = false := by
  change scan (bucketHit table3) (5336205 :: downCost.drop 6) 2 52000603 2136459 = false
  exact scan_reassemble (bucketHit table3) 5336205 (downCost.drop 6) 2 52000603 2136459
    (by decide) (by decide) checkDown3chunk83 checkDown3chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk86 :
    scan (bucketHit table3) (downCost.drop 5) 1 48709623 5427439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk87 :
    scan (bucketHit table3) (downCost.drop 4) 2 52000603 2136459 = false := by
  change scan (bucketHit table3) (3290980 :: downCost.drop 5) 2 52000603 2136459 = false
  exact scan_reassemble (bucketHit table3) 3290980 (downCost.drop 5) 2 52000603 2136459
    (by decide) (by decide) checkDown3chunk85 checkDown3chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk88 :
    scan (bucketHit table3) (downCost.drop 4) 1 49469058 4668004 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk89 :
    scan (bucketHit table3) (downCost.drop 3) 2 52000603 2136459 = false := by
  change scan (bucketHit table3) (2531545 :: downCost.drop 4) 2 52000603 2136459 = false
  exact scan_reassemble (bucketHit table3) 2531545 (downCost.drop 4) 2 52000603 2136459
    (by decide) (by decide) checkDown3chunk87 checkDown3chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk90 :
    scan (bucketHit table3) (downCost.drop 2) 3 54137062 0 = false := by
  change scan (bucketHit table3) (2136459 :: downCost.drop 3) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 2136459 (downCost.drop 3) 3 54137062 0
    (by decide) (by decide) checkDown3chunk78 checkDown3chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk91 :
    scan (bucketHit table3) (downCost.drop 8) 2 52822424 1314638 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk92 :
    scan (bucketHit table3) (downCost.drop 8) 1 45502965 8634097 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk93 :
    scan (bucketHit table3) (downCost.drop 7) 2 52822424 1314638 = false := by
  change scan (bucketHit table3) (7319459 :: downCost.drop 8) 2 52822424 1314638 = false
  exact scan_reassemble (bucketHit table3) 7319459 (downCost.drop 8) 2 52822424 1314638
    (by decide) (by decide) checkDown3chunk91 checkDown3chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk94 :
    scan (bucketHit table3) (downCost.drop 7) 1 45761718 8375344 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk95 :
    scan (bucketHit table3) (downCost.drop 6) 2 52822424 1314638 = false := by
  change scan (bucketHit table3) (7060706 :: downCost.drop 7) 2 52822424 1314638 = false
  exact scan_reassemble (bucketHit table3) 7060706 (downCost.drop 7) 2 52822424 1314638
    (by decide) (by decide) checkDown3chunk93 checkDown3chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk96 :
    scan (bucketHit table3) (downCost.drop 6) 1 47486219 6650843 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk97 :
    scan (bucketHit table3) (downCost.drop 5) 2 52822424 1314638 = false := by
  change scan (bucketHit table3) (5336205 :: downCost.drop 6) 2 52822424 1314638 = false
  exact scan_reassemble (bucketHit table3) 5336205 (downCost.drop 6) 2 52822424 1314638
    (by decide) (by decide) checkDown3chunk95 checkDown3chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk98 :
    scan (bucketHit table3) (downCost.drop 5) 1 49531444 4605618 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk99 :
    scan (bucketHit table3) (downCost.drop 4) 2 52822424 1314638 = false := by
  change scan (bucketHit table3) (3290980 :: downCost.drop 5) 2 52822424 1314638 = false
  exact scan_reassemble (bucketHit table3) 3290980 (downCost.drop 5) 2 52822424 1314638
    (by decide) (by decide) checkDown3chunk97 checkDown3chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk100 :
    scan (bucketHit table3) (downCost.drop 4) 1 50290879 3846183 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk101 :
    scan (bucketHit table3) (downCost.drop 3) 2 52822424 1314638 = false := by
  change scan (bucketHit table3) (2531545 :: downCost.drop 4) 2 52822424 1314638 = false
  exact scan_reassemble (bucketHit table3) 2531545 (downCost.drop 4) 2 52822424 1314638
    (by decide) (by decide) checkDown3chunk99 checkDown3chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk102 :
    scan (bucketHit table3) (downCost.drop 3) 1 50685965 3451097 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk103 :
    scan (bucketHit table3) (downCost.drop 2) 2 52822424 1314638 = false := by
  change scan (bucketHit table3) (2136459 :: downCost.drop 3) 2 52822424 1314638 = false
  exact scan_reassemble (bucketHit table3) 2136459 (downCost.drop 3) 2 52822424 1314638
    (by decide) (by decide) checkDown3chunk101 checkDown3chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk104 :
    scan (bucketHit table3) (downCost.drop 1) 3 54137062 0 = false := by
  change scan (bucketHit table3) (1314638 :: downCost.drop 2) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 1314638 (downCost.drop 2) 3 54137062 0
    (by decide) (by decide) checkDown3chunk90 checkDown3chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk105 :
    scan (bucketHit table3) (downCost.drop 8) 2 54137062 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk106 :
    scan (bucketHit table3) (downCost.drop 8) 1 46817603 7319459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk107 :
    scan (bucketHit table3) (downCost.drop 7) 2 54137062 0 = false := by
  change scan (bucketHit table3) (7319459 :: downCost.drop 8) 2 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 7319459 (downCost.drop 8) 2 54137062 0
    (by decide) (by decide) checkDown3chunk105 checkDown3chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk108 :
    scan (bucketHit table3) (downCost.drop 7) 1 47076356 7060706 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk109 :
    scan (bucketHit table3) (downCost.drop 6) 2 54137062 0 = false := by
  change scan (bucketHit table3) (7060706 :: downCost.drop 7) 2 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 7060706 (downCost.drop 7) 2 54137062 0
    (by decide) (by decide) checkDown3chunk107 checkDown3chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk110 :
    scan (bucketHit table3) (downCost.drop 6) 1 48800857 5336205 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk111 :
    scan (bucketHit table3) (downCost.drop 5) 2 54137062 0 = false := by
  change scan (bucketHit table3) (5336205 :: downCost.drop 6) 2 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 5336205 (downCost.drop 6) 2 54137062 0
    (by decide) (by decide) checkDown3chunk109 checkDown3chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk112 :
    scan (bucketHit table3) (downCost.drop 5) 1 50846082 3290980 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk113 :
    scan (bucketHit table3) (downCost.drop 4) 2 54137062 0 = false := by
  change scan (bucketHit table3) (3290980 :: downCost.drop 5) 2 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 3290980 (downCost.drop 5) 2 54137062 0
    (by decide) (by decide) checkDown3chunk111 checkDown3chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk114 :
    scan (bucketHit table3) (downCost.drop 4) 1 51605517 2531545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk115 :
    scan (bucketHit table3) (downCost.drop 3) 2 54137062 0 = false := by
  change scan (bucketHit table3) (2531545 :: downCost.drop 4) 2 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 2531545 (downCost.drop 4) 2 54137062 0
    (by decide) (by decide) checkDown3chunk113 checkDown3chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk116 :
    scan (bucketHit table3) (downCost.drop 3) 1 52000603 2136459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk117 :
    scan (bucketHit table3) (downCost.drop 2) 2 54137062 0 = false := by
  change scan (bucketHit table3) (2136459 :: downCost.drop 3) 2 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 2136459 (downCost.drop 3) 2 54137062 0
    (by decide) (by decide) checkDown3chunk115 checkDown3chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk118 :
    scan (bucketHit table3) (downCost.drop 2) 1 52822424 1314638 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3chunk119 :
    scan (bucketHit table3) (downCost.drop 1) 2 54137062 0 = false := by
  change scan (bucketHit table3) (1314638 :: downCost.drop 2) 2 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 1314638 (downCost.drop 2) 2 54137062 0
    (by decide) (by decide) checkDown3chunk117 checkDown3chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown3 :
    scan (bucketHit table3) (downCost.drop 0) 3 54137062 0 = false := by
  change scan (bucketHit table3) (0 :: downCost.drop 1) 3 54137062 0 = false
  exact scan_reassemble (bucketHit table3) 0 (downCost.drop 1) 3 54137062 0
    (by decide) (by decide) checkDown3chunk104 checkDown3chunk119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    q ≠ 126065450 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 126065450 62122783 3 3451097 7985721 downCost upCost queries table3 downOrder upOrder qBound
  · exact floor ([0,1314638,2136459] : List ℕ).toFinset downCost.toFinset 3 2136459 3451097
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([460808,2942989,4581924] : List ℕ).toFinset upCost.toFinset 3 4581924 7985721
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp3
  · exact checkDown3
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro q hq x y hx hy same part
  have cases : x.card=1 ∨ x.card=2 ∨ x.card=3 := by omega
  rcases cases with c1 | c2 | c3
  · exact row1 x y hx hy c1 (same.symm.trans c1) hq
  · exact row2 x y hx hy c2 (same.symm.trans c2) hq
  · exact row3 x y hx hy c3 (same.symm.trans c3) hq
end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := SparseExchangePoints.answer
