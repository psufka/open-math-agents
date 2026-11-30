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

private def table5 : Array (List ℕ) := #[[9787588],[16121868,19518637,19659987,23056756,35278905],[16855604,20252373],[13995966],[9886794,13762097,21149305],[9869062,22882257],[10209845,13606614,15020885,17334142,20730911],[14522820,17919589],[11670121],[14104426,15823756],[13705820,16373994,20549473,29387189,32783958],[10124526,10257909,10552174,13521295,13948943],[],[12179243,15465759,18862528,19003878,22400647,35413842],[16199495,16578827,19596264],[12525938,14048149,15047365],[10633648,14030417,27043612],[10201632],[16678033,20074802],[12914012],[9332718,12729487],[13448317,24710828],[9684296,28731080,32127849],[9601800,9896065,13292834],[23165233,26562002,28312686,39575197],[12314180,20740182],[],[14183086],[10627235,10768585,14165354,26387503],[19317177,20839388,24236157],[12656509],[12257903,14926077,15966413],[12073378],[10969564,11110914,11839509,14507683],[14420818,17817587],[],[12600232,13599448,16475535,38919088],[12582500,20084073,20495787,23892556],[18344441],[14929940,18326709],[],[11860591,20974325,24371094],[12000400,16419258],[12837964,16234733],[12604095,16000864,17744609],[10172105,10313455,10454805,13851574,21717316,25114085,26864769],[14192357,17589126],[17760803,21298922],[12023279,15819426],[],[17688332,19391471,22788240],[10115828,14273831,17670600,30683795],[10343017,11848780,25135680,28532449],[9697434,11204482,16161755,21242645],[],[12315238,12972901,16369670],[11947986,14616160,15344755,18012929,31026124],[9515996],[9743185],[16896524,17104694,20642813],[11367170,13482023,16878792,24380365],[10768104],[],[11840567],[9686908,24479571,27876340],[9453039,11156178,14552947,16296692],[17134256,20531025],[],[11212978,13007352,14609747,14751097,18147866,30370015],[10196030,10575362],[24804168],[9777636,16240415],[12825914,16222683],[9494938,10674568,12425252,15822021,23687763,27084532],[12407520],[11975504],[20458047,25538937],[10500069,13168243,13896838,16565012],[16478147,19874916],[16244278,18912452,19641047,22309221],[12351243,16059753],[9919253],[20401770,21400986,24939105],[16987269,20384038,22134722],[10392650,16586607,19983376],[16568875,23031654,26428423],[12740090,16136859],[22613260],[9940848,13337617,14661424,18058193,19801938,24882828],[10987867],[],[16512598,18256343,21653112,23356251,34666307],[9442272,10683839,14080608,15831292],[11639623,29100460],[10265445],[],[15930498,19327267,27193009,30589778],[11754763,12166477,15912766],[11981952,12083981,15480750,26774615],[29044183],[10209168,14796361,17464535,18193130,20861304],[10331758,14611836],[],[11566645,16647535],[],[15138690,18535459,28444351],[9609336,10021050,13417819,15120958],[11292173,14688942],[16989864],[11510368,11889700],[10358238,11325843,26118506],[11091974,18957716,22354485],[10344105,15064681,16808426,18773191,20205195],[],[11101229,12851913,16390032,20808890,27652543],[11834965],[],[14482581,17879350],[14464849],[10636064,12313503,14032833,20226790,23623559,25326698],[12654286,16051055,16333755,20209058,27596266],[10217670],[23781103,27177872],[14505460,18301607,20969781,21698376,24366550],[18117082],[17883213,20551387],[20152781,26996434],[11969902],[18643936,22040705],[13905628,18626204],[11555878,14797419,18194188],[20495110,24670589],[9644057,11998177,14379025,15394946],[12225366,15622135,30414798],[11579783,23124994,26521763],[10056288,13849351,19360973],[11499601],[19895278,31157789],[11081207,12322774,12734488,16131257],[9881789],[18778873,22175642],[18761141],[9674907,10899769,13071676,13213026,16609795,28831944],[10408643,13805412,20630047],[13057543,13722916],[9958895,11526081,27286349,30683118],[12259817,16435296,19103470],[9400179,9827827,18704864,22413374],[],[14889701,18286470],[10425098,12078379,12457711,15475148],[9927033,10926249,22940228,26336997],[11659985,19047193,22922496],[11227969,12931108],[11377287,12415567,12556917,15953686,24791402,28966881],[9752534,10131866,13149303],[12401434],[9302786,10869972,20596651,27421286,30818055],[11603708,11983040,18447361,22866219],[9633290],[9343395,19051056,22447825,24191570],[16619066],[9645115],[22284119,25680888],[22266387],[12274999,16718272,20115041,21865725,33128236],[10078164,14293221,24135293,25838432,29235201],[10811900,16562789,18019208],[31582641,34979410],[12747626,16144395,19940542,22608716],[12870216],[],[9478332,18394947,21791716],[10212068,11324621,14721390,15962957],[9780052],[11370626,23343485],[16436354],[32472127],[9422055,13637112,14048826,17445595],[10155791,12113617,13864301],[11879748,30926532,34323301],[12091517,15488286,15900000,17603139,20999908,22743653],[9741767,13138536],[13639687],[9787772,14373423],[10544638,13941407],[15270355,18667124,20417808],[11142165,22687376],[11313842,14851961,16571291],[13583410,17121529,18872213,22268982,30134724,33531493],[9596570,11299709,14317146,14696478],[9768247,13165016],[11223639,24236834,26905008],[16947030,20343799],[9876704,13273473,14795684],[12983578,22691239,26088008],[9922709,13717314],[9888529,11565968,13285298,24579163],[26848731],[9470135,20732646],[10657733,14195852,23033568,26430337],[10431831,17933404,29478615,32875384],[10643600,14040369,14452083],[12508907,29060221],[16387809,19784578,21108385,24505154,26248899],[14038059,17434828],[],[10687295,14084064],[],[11700905,23923054],[12538469],[18357207,20076537],[11717099,22377459,25774228,33639970,37036739],[9775722,14804955,18201724,18613438],[33221576],[],[11938637,21243322,24640091],[13381950,16778719,19091976],[10118051],[10031186,12963556,13427955,18013606],[12465491,15862260],[9612792,21585651,24982420],[11882360,12310008],[14954025,18492144],[10540308,11060990,13937077,15687761],[10355783,14939892,17957329,18336661],[10121914,11841244,13408430,16805199,32565467],[12391482,14142166,17538935,25404677,28801446],[9966431,11710176],[9322133,18435867],[],[11090552,12183573],[10065637,11809382,15206151,16909290,28219346],[9384331,20929542,24326311],[11653899,22653499],[11825576,15222345,15363695,18760464,26673751,30070520,31773659],[11235505,19101247,22498016],[10490720],[9465805],[24748568,28145337],[9310322,11515639,22597222],[11017574,14414343,24330174],[],[10434443,11527464],[9330629,10200574,12868748,25090897,28487666],[10016049],[21997390],[11960513,15357282,31117550],[10943565,12694249,14652075,16091018,18445138,21841907],[10542903,36861759],[10525171,18026744],[15676994],[],[10361465,12326230,13758234],[14595798],[9943071,14361929,21205582],[10780635,12212639,14177404,25225834,28622603]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp5 : scan (rejectedDemand queries 126065450 9273622 table5) upCost 5 52849161 0 = false := by
  decide +kernel


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk0 :
    scan (bucketHit table5) (downCost.drop 5) 5 39575197 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk1 :
    scan (bucketHit table5) (downCost.drop 6) 4 36284217 3290980 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk2 :
    scan (bucketHit table5) (downCost.drop 6) 3 30948012 8627185 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk3 :
    scan (bucketHit table5) (downCost.drop 5) 4 36284217 3290980 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 4 36284217 3290980 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 4 36284217 3290980
    (by decide) (by decide) checkDown5chunk1 checkDown5chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk4 :
    scan (bucketHit table5) (downCost.drop 4) 5 39575197 0 = false := by
  change scan (bucketHit table5) (3290980 :: downCost.drop 5) 5 39575197 0 = false
  exact scan_reassemble (bucketHit table5) 3290980 (downCost.drop 5) 5 39575197 0
    (by decide) (by decide) checkDown5chunk0 checkDown5chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk5 :
    scan (bucketHit table5) (downCost.drop 6) 4 37043652 2531545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk6 :
    scan (bucketHit table5) (downCost.drop 7) 3 31707447 7867750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk7 :
    scan (bucketHit table5) (downCost.drop 7) 2 24646741 14928456 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk8 :
    scan (bucketHit table5) (downCost.drop 6) 3 31707447 7867750 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 3 31707447 7867750 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 3 31707447 7867750
    (by decide) (by decide) checkDown5chunk6 checkDown5chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk9 :
    scan (bucketHit table5) (downCost.drop 5) 4 37043652 2531545 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 4 37043652 2531545 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 4 37043652 2531545
    (by decide) (by decide) checkDown5chunk5 checkDown5chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk10 :
    scan (bucketHit table5) (downCost.drop 9) 3 33752672 5822525 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk11 :
    scan (bucketHit table5) (downCost.drop 9) 2 25938836 13636361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk12 :
    scan (bucketHit table5) (downCost.drop 8) 3 33752672 5822525 = false := by
  change scan (bucketHit table5) (7813836 :: downCost.drop 9) 3 33752672 5822525 = false
  exact scan_reassemble (bucketHit table5) 7813836 (downCost.drop 9) 3 33752672 5822525
    (by decide) (by decide) checkDown5chunk10 checkDown5chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk13 :
    scan (bucketHit table5) (downCost.drop 8) 2 26433213 13141984 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk14 :
    scan (bucketHit table5) (downCost.drop 7) 3 33752672 5822525 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 3 33752672 5822525 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 3 33752672 5822525
    (by decide) (by decide) checkDown5chunk12 checkDown5chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk15 :
    scan (bucketHit table5) (downCost.drop 7) 2 26691966 12883231 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk16 :
    scan (bucketHit table5) (downCost.drop 6) 3 33752672 5822525 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 3 33752672 5822525 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 3 33752672 5822525
    (by decide) (by decide) checkDown5chunk14 checkDown5chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk17 :
    scan (bucketHit table5) (downCost.drop 8) 2 28416467 11158730 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk18 :
    scan (bucketHit table5) (downCost.drop 8) 1 21097008 18478189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk19 :
    scan (bucketHit table5) (downCost.drop 7) 2 28416467 11158730 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 28416467 11158730 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 28416467 11158730
    (by decide) (by decide) checkDown5chunk17 checkDown5chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk20 :
    scan (bucketHit table5) (downCost.drop 7) 1 21355761 18219436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk21 :
    scan (bucketHit table5) (downCost.drop 6) 2 28416467 11158730 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 28416467 11158730 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 28416467 11158730
    (by decide) (by decide) checkDown5chunk19 checkDown5chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk22 :
    scan (bucketHit table5) (downCost.drop 5) 3 33752672 5822525 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 3 33752672 5822525 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 3 33752672 5822525
    (by decide) (by decide) checkDown5chunk16 checkDown5chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk23 :
    scan (bucketHit table5) (downCost.drop 4) 4 37043652 2531545 = false := by
  change scan (bucketHit table5) (3290980 :: downCost.drop 5) 4 37043652 2531545 = false
  exact scan_reassemble (bucketHit table5) 3290980 (downCost.drop 5) 4 37043652 2531545
    (by decide) (by decide) checkDown5chunk9 checkDown5chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk24 :
    scan (bucketHit table5) (downCost.drop 3) 5 39575197 0 = false := by
  change scan (bucketHit table5) (2531545 :: downCost.drop 4) 5 39575197 0 = false
  exact scan_reassemble (bucketHit table5) 2531545 (downCost.drop 4) 5 39575197 0
    (by decide) (by decide) checkDown5chunk4 checkDown5chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk25 :
    scan (bucketHit table5) (downCost.drop 6) 4 37438738 2136459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk26 :
    scan (bucketHit table5) (downCost.drop 7) 3 32102533 7472664 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk27 :
    scan (bucketHit table5) (downCost.drop 7) 2 25041827 14533370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk28 :
    scan (bucketHit table5) (downCost.drop 6) 3 32102533 7472664 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 3 32102533 7472664 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 3 32102533 7472664
    (by decide) (by decide) checkDown5chunk26 checkDown5chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk29 :
    scan (bucketHit table5) (downCost.drop 5) 4 37438738 2136459 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 4 37438738 2136459 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 4 37438738 2136459
    (by decide) (by decide) checkDown5chunk25 checkDown5chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk30 :
    scan (bucketHit table5) (downCost.drop 10) 3 34147758 5427439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk31 :
    scan (bucketHit table5) (downCost.drop 10) 2 26097986 13477211 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk32 :
    scan (bucketHit table5) (downCost.drop 9) 3 34147758 5427439 = false := by
  change scan (bucketHit table5) (8049772 :: downCost.drop 10) 3 34147758 5427439 = false
  exact scan_reassemble (bucketHit table5) 8049772 (downCost.drop 10) 3 34147758 5427439
    (by decide) (by decide) checkDown5chunk30 checkDown5chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk33 :
    scan (bucketHit table5) (downCost.drop 9) 2 26333922 13241275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk34 :
    scan (bucketHit table5) (downCost.drop 8) 3 34147758 5427439 = false := by
  change scan (bucketHit table5) (7813836 :: downCost.drop 9) 3 34147758 5427439 = false
  exact scan_reassemble (bucketHit table5) 7813836 (downCost.drop 9) 3 34147758 5427439
    (by decide) (by decide) checkDown5chunk32 checkDown5chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk35 :
    scan (bucketHit table5) (downCost.drop 8) 2 26828299 12746898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk36 :
    scan (bucketHit table5) (downCost.drop 7) 3 34147758 5427439 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 3 34147758 5427439 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 3 34147758 5427439
    (by decide) (by decide) checkDown5chunk34 checkDown5chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk37 :
    scan (bucketHit table5) (downCost.drop 7) 2 27087052 12488145 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk38 :
    scan (bucketHit table5) (downCost.drop 6) 3 34147758 5427439 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 3 34147758 5427439 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 3 34147758 5427439
    (by decide) (by decide) checkDown5chunk36 checkDown5chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk39 :
    scan (bucketHit table5) (downCost.drop 8) 2 28811553 10763644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk40 :
    scan (bucketHit table5) (downCost.drop 8) 1 21492094 18083103 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk41 :
    scan (bucketHit table5) (downCost.drop 7) 2 28811553 10763644 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 28811553 10763644 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 28811553 10763644
    (by decide) (by decide) checkDown5chunk39 checkDown5chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk42 :
    scan (bucketHit table5) (downCost.drop 7) 1 21750847 17824350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk43 :
    scan (bucketHit table5) (downCost.drop 6) 2 28811553 10763644 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 28811553 10763644 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 28811553 10763644
    (by decide) (by decide) checkDown5chunk41 checkDown5chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk44 :
    scan (bucketHit table5) (downCost.drop 5) 3 34147758 5427439 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 3 34147758 5427439 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 3 34147758 5427439
    (by decide) (by decide) checkDown5chunk38 checkDown5chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk45 :
    scan (bucketHit table5) (downCost.drop 4) 4 37438738 2136459 = false := by
  change scan (bucketHit table5) (3290980 :: downCost.drop 5) 4 37438738 2136459 = false
  exact scan_reassemble (bucketHit table5) 3290980 (downCost.drop 5) 4 37438738 2136459
    (by decide) (by decide) checkDown5chunk29 checkDown5chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk46 :
    scan (bucketHit table5) (downCost.drop 10) 3 34907193 4668004 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk47 :
    scan (bucketHit table5) (downCost.drop 10) 2 26857421 12717776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk48 :
    scan (bucketHit table5) (downCost.drop 9) 3 34907193 4668004 = false := by
  change scan (bucketHit table5) (8049772 :: downCost.drop 10) 3 34907193 4668004 = false
  exact scan_reassemble (bucketHit table5) 8049772 (downCost.drop 10) 3 34907193 4668004
    (by decide) (by decide) checkDown5chunk46 checkDown5chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk49 :
    scan (bucketHit table5) (downCost.drop 9) 2 27093357 12481840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk50 :
    scan (bucketHit table5) (downCost.drop 8) 3 34907193 4668004 = false := by
  change scan (bucketHit table5) (7813836 :: downCost.drop 9) 3 34907193 4668004 = false
  exact scan_reassemble (bucketHit table5) 7813836 (downCost.drop 9) 3 34907193 4668004
    (by decide) (by decide) checkDown5chunk48 checkDown5chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk51 :
    scan (bucketHit table5) (downCost.drop 8) 2 27587734 11987463 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk52 :
    scan (bucketHit table5) (downCost.drop 7) 3 34907193 4668004 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 3 34907193 4668004 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 3 34907193 4668004
    (by decide) (by decide) checkDown5chunk50 checkDown5chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk53 :
    scan (bucketHit table5) (downCost.drop 8) 2 27846487 11728710 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk54 :
    scan (bucketHit table5) (downCost.drop 8) 1 20527028 19048169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk55 :
    scan (bucketHit table5) (downCost.drop 7) 2 27846487 11728710 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 27846487 11728710 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 27846487 11728710
    (by decide) (by decide) checkDown5chunk53 checkDown5chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk56 :
    scan (bucketHit table5) (downCost.drop 6) 3 34907193 4668004 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 3 34907193 4668004 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 3 34907193 4668004
    (by decide) (by decide) checkDown5chunk52 checkDown5chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk57 :
    scan (bucketHit table5) (downCost.drop 8) 2 29570988 10004209 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk58 :
    scan (bucketHit table5) (downCost.drop 8) 1 22251529 17323668 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk59 :
    scan (bucketHit table5) (downCost.drop 7) 2 29570988 10004209 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 29570988 10004209 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 29570988 10004209
    (by decide) (by decide) checkDown5chunk57 checkDown5chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk60 :
    scan (bucketHit table5) (downCost.drop 7) 1 22510282 17064915 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk61 :
    scan (bucketHit table5) (downCost.drop 6) 2 29570988 10004209 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 29570988 10004209 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 29570988 10004209
    (by decide) (by decide) checkDown5chunk59 checkDown5chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk62 :
    scan (bucketHit table5) (downCost.drop 5) 3 34907193 4668004 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 3 34907193 4668004 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 3 34907193 4668004
    (by decide) (by decide) checkDown5chunk56 checkDown5chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk63 :
    scan (bucketHit table5) (downCost.drop 8) 2 31616213 7958984 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk64 :
    scan (bucketHit table5) (downCost.drop 8) 1 24296754 15278443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk65 :
    scan (bucketHit table5) (downCost.drop 7) 2 31616213 7958984 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 31616213 7958984 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 31616213 7958984
    (by decide) (by decide) checkDown5chunk63 checkDown5chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk66 :
    scan (bucketHit table5) (downCost.drop 7) 1 24555507 15019690 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk67 :
    scan (bucketHit table5) (downCost.drop 6) 2 31616213 7958984 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 31616213 7958984 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 31616213 7958984
    (by decide) (by decide) checkDown5chunk65 checkDown5chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk68 :
    scan (bucketHit table5) (downCost.drop 6) 1 26280008 13295189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk69 :
    scan (bucketHit table5) (downCost.drop 5) 2 31616213 7958984 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 2 31616213 7958984 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 2 31616213 7958984
    (by decide) (by decide) checkDown5chunk67 checkDown5chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk70 :
    scan (bucketHit table5) (downCost.drop 4) 3 34907193 4668004 = false := by
  change scan (bucketHit table5) (3290980 :: downCost.drop 5) 3 34907193 4668004 = false
  exact scan_reassemble (bucketHit table5) 3290980 (downCost.drop 5) 3 34907193 4668004
    (by decide) (by decide) checkDown5chunk62 checkDown5chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk71 :
    scan (bucketHit table5) (downCost.drop 3) 4 37438738 2136459 = false := by
  change scan (bucketHit table5) (2531545 :: downCost.drop 4) 4 37438738 2136459 = false
  exact scan_reassemble (bucketHit table5) 2531545 (downCost.drop 4) 4 37438738 2136459
    (by decide) (by decide) checkDown5chunk45 checkDown5chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk72 :
    scan (bucketHit table5) (downCost.drop 2) 5 39575197 0 = false := by
  change scan (bucketHit table5) (2136459 :: downCost.drop 3) 5 39575197 0 = false
  exact scan_reassemble (bucketHit table5) 2136459 (downCost.drop 3) 5 39575197 0
    (by decide) (by decide) checkDown5chunk24 checkDown5chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk73 :
    scan (bucketHit table5) (downCost.drop 7) 4 38260559 1314638 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk74 :
    scan (bucketHit table5) (downCost.drop 7) 3 31199853 8375344 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk75 :
    scan (bucketHit table5) (downCost.drop 6) 4 38260559 1314638 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 4 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 4 38260559 1314638
    (by decide) (by decide) checkDown5chunk73 checkDown5chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk76 :
    scan (bucketHit table5) (downCost.drop 8) 3 32924354 6650843 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk77 :
    scan (bucketHit table5) (downCost.drop 8) 2 25604895 13970302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk78 :
    scan (bucketHit table5) (downCost.drop 7) 3 32924354 6650843 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 3 32924354 6650843 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 3 32924354 6650843
    (by decide) (by decide) checkDown5chunk76 checkDown5chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk79 :
    scan (bucketHit table5) (downCost.drop 7) 2 25863648 13711549 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk80 :
    scan (bucketHit table5) (downCost.drop 6) 3 32924354 6650843 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 3 32924354 6650843 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 3 32924354 6650843
    (by decide) (by decide) checkDown5chunk78 checkDown5chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk81 :
    scan (bucketHit table5) (downCost.drop 5) 4 38260559 1314638 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 4 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 4 38260559 1314638
    (by decide) (by decide) checkDown5chunk75 checkDown5chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk82 :
    scan (bucketHit table5) (downCost.drop 10) 3 34969579 4605618 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk83 :
    scan (bucketHit table5) (downCost.drop 10) 2 26919807 12655390 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk84 :
    scan (bucketHit table5) (downCost.drop 9) 3 34969579 4605618 = false := by
  change scan (bucketHit table5) (8049772 :: downCost.drop 10) 3 34969579 4605618 = false
  exact scan_reassemble (bucketHit table5) 8049772 (downCost.drop 10) 3 34969579 4605618
    (by decide) (by decide) checkDown5chunk82 checkDown5chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk85 :
    scan (bucketHit table5) (downCost.drop 9) 2 27155743 12419454 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk86 :
    scan (bucketHit table5) (downCost.drop 8) 3 34969579 4605618 = false := by
  change scan (bucketHit table5) (7813836 :: downCost.drop 9) 3 34969579 4605618 = false
  exact scan_reassemble (bucketHit table5) 7813836 (downCost.drop 9) 3 34969579 4605618
    (by decide) (by decide) checkDown5chunk84 checkDown5chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk87 :
    scan (bucketHit table5) (downCost.drop 8) 2 27650120 11925077 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk88 :
    scan (bucketHit table5) (downCost.drop 7) 3 34969579 4605618 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 3 34969579 4605618 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 3 34969579 4605618
    (by decide) (by decide) checkDown5chunk86 checkDown5chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk89 :
    scan (bucketHit table5) (downCost.drop 8) 2 27908873 11666324 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk90 :
    scan (bucketHit table5) (downCost.drop 8) 1 20589414 18985783 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk91 :
    scan (bucketHit table5) (downCost.drop 7) 2 27908873 11666324 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 27908873 11666324 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 27908873 11666324
    (by decide) (by decide) checkDown5chunk89 checkDown5chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk92 :
    scan (bucketHit table5) (downCost.drop 6) 3 34969579 4605618 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 3 34969579 4605618 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 3 34969579 4605618
    (by decide) (by decide) checkDown5chunk88 checkDown5chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk93 :
    scan (bucketHit table5) (downCost.drop 8) 2 29633374 9941823 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk94 :
    scan (bucketHit table5) (downCost.drop 8) 1 22313915 17261282 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk95 :
    scan (bucketHit table5) (downCost.drop 7) 2 29633374 9941823 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 29633374 9941823 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 29633374 9941823
    (by decide) (by decide) checkDown5chunk93 checkDown5chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk96 :
    scan (bucketHit table5) (downCost.drop 7) 1 22572668 17002529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk97 :
    scan (bucketHit table5) (downCost.drop 6) 2 29633374 9941823 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 29633374 9941823 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 29633374 9941823
    (by decide) (by decide) checkDown5chunk95 checkDown5chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk98 :
    scan (bucketHit table5) (downCost.drop 5) 3 34969579 4605618 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 3 34969579 4605618 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 3 34969579 4605618
    (by decide) (by decide) checkDown5chunk92 checkDown5chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk99 :
    scan (bucketHit table5) (downCost.drop 4) 4 38260559 1314638 = false := by
  change scan (bucketHit table5) (3290980 :: downCost.drop 5) 4 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 3290980 (downCost.drop 5) 4 38260559 1314638
    (by decide) (by decide) checkDown5chunk81 checkDown5chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk100 :
    scan (bucketHit table5) (downCost.drop 12) 3 35729014 3846183 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk101 :
    scan (bucketHit table5) (downCost.drop 12) 2 26411585 13163612 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk102 :
    scan (bucketHit table5) (downCost.drop 11) 3 35729014 3846183 = false := by
  change scan (bucketHit table5) (9317429 :: downCost.drop 12) 3 35729014 3846183 = false
  exact scan_reassemble (bucketHit table5) 9317429 (downCost.drop 12) 3 35729014 3846183
    (by decide) (by decide) checkDown5chunk100 checkDown5chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk103 :
    scan (bucketHit table5) (downCost.drop 11) 2 26605991 12969206 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk104 :
    scan (bucketHit table5) (downCost.drop 10) 3 35729014 3846183 = false := by
  change scan (bucketHit table5) (9123023 :: downCost.drop 11) 3 35729014 3846183 = false
  exact scan_reassemble (bucketHit table5) 9123023 (downCost.drop 11) 3 35729014 3846183
    (by decide) (by decide) checkDown5chunk102 checkDown5chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk105 :
    scan (bucketHit table5) (downCost.drop 10) 2 27679242 11895955 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk106 :
    scan (bucketHit table5) (downCost.drop 9) 3 35729014 3846183 = false := by
  change scan (bucketHit table5) (8049772 :: downCost.drop 10) 3 35729014 3846183 = false
  exact scan_reassemble (bucketHit table5) 8049772 (downCost.drop 10) 3 35729014 3846183
    (by decide) (by decide) checkDown5chunk104 checkDown5chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk107 :
    scan (bucketHit table5) (downCost.drop 9) 2 27915178 11660019 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk108 :
    scan (bucketHit table5) (downCost.drop 8) 3 35729014 3846183 = false := by
  change scan (bucketHit table5) (7813836 :: downCost.drop 9) 3 35729014 3846183 = false
  exact scan_reassemble (bucketHit table5) 7813836 (downCost.drop 9) 3 35729014 3846183
    (by decide) (by decide) checkDown5chunk106 checkDown5chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk109 :
    scan (bucketHit table5) (downCost.drop 8) 2 28409555 11165642 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk110 :
    scan (bucketHit table5) (downCost.drop 7) 3 35729014 3846183 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 3 35729014 3846183 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 3 35729014 3846183
    (by decide) (by decide) checkDown5chunk108 checkDown5chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk111 :
    scan (bucketHit table5) (downCost.drop 8) 2 28668308 10906889 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk112 :
    scan (bucketHit table5) (downCost.drop 8) 1 21348849 18226348 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk113 :
    scan (bucketHit table5) (downCost.drop 7) 2 28668308 10906889 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 28668308 10906889 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 28668308 10906889
    (by decide) (by decide) checkDown5chunk111 checkDown5chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk114 :
    scan (bucketHit table5) (downCost.drop 6) 3 35729014 3846183 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 3 35729014 3846183 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 3 35729014 3846183
    (by decide) (by decide) checkDown5chunk110 checkDown5chunk113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk115 :
    scan (bucketHit table5) (downCost.drop 8) 2 30392809 9182388 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk116 :
    scan (bucketHit table5) (downCost.drop 8) 1 23073350 16501847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk117 :
    scan (bucketHit table5) (downCost.drop 7) 2 30392809 9182388 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 30392809 9182388 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 30392809 9182388
    (by decide) (by decide) checkDown5chunk115 checkDown5chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk118 :
    scan (bucketHit table5) (downCost.drop 7) 1 23332103 16243094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk119 :
    scan (bucketHit table5) (downCost.drop 6) 2 30392809 9182388 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 30392809 9182388 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 30392809 9182388
    (by decide) (by decide) checkDown5chunk117 checkDown5chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk120 :
    scan (bucketHit table5) (downCost.drop 5) 3 35729014 3846183 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 3 35729014 3846183 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 3 35729014 3846183
    (by decide) (by decide) checkDown5chunk114 checkDown5chunk119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk121 :
    scan (bucketHit table5) (downCost.drop 8) 2 32438034 7137163 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk122 :
    scan (bucketHit table5) (downCost.drop 8) 1 25118575 14456622 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk123 :
    scan (bucketHit table5) (downCost.drop 7) 2 32438034 7137163 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 32438034 7137163 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 32438034 7137163
    (by decide) (by decide) checkDown5chunk121 checkDown5chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk124 :
    scan (bucketHit table5) (downCost.drop 7) 1 25377328 14197869 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk125 :
    scan (bucketHit table5) (downCost.drop 6) 2 32438034 7137163 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 32438034 7137163 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 32438034 7137163
    (by decide) (by decide) checkDown5chunk123 checkDown5chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk126 :
    scan (bucketHit table5) (downCost.drop 6) 1 27101829 12473368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk127 :
    scan (bucketHit table5) (downCost.drop 5) 2 32438034 7137163 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 2 32438034 7137163 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 2 32438034 7137163
    (by decide) (by decide) checkDown5chunk125 checkDown5chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk128 :
    scan (bucketHit table5) (downCost.drop 4) 3 35729014 3846183 = false := by
  change scan (bucketHit table5) (3290980 :: downCost.drop 5) 3 35729014 3846183 = false
  exact scan_reassemble (bucketHit table5) 3290980 (downCost.drop 5) 3 35729014 3846183
    (by decide) (by decide) checkDown5chunk120 checkDown5chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk129 :
    scan (bucketHit table5) (downCost.drop 3) 4 38260559 1314638 = false := by
  change scan (bucketHit table5) (2531545 :: downCost.drop 4) 4 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 2531545 (downCost.drop 4) 4 38260559 1314638
    (by decide) (by decide) checkDown5chunk99 checkDown5chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk130 :
    scan (bucketHit table5) (downCost.drop 12) 3 36124100 3451097 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk131 :
    scan (bucketHit table5) (downCost.drop 12) 2 26806671 12768526 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk132 :
    scan (bucketHit table5) (downCost.drop 11) 3 36124100 3451097 = false := by
  change scan (bucketHit table5) (9317429 :: downCost.drop 12) 3 36124100 3451097 = false
  exact scan_reassemble (bucketHit table5) 9317429 (downCost.drop 12) 3 36124100 3451097
    (by decide) (by decide) checkDown5chunk130 checkDown5chunk131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk133 :
    scan (bucketHit table5) (downCost.drop 11) 2 27001077 12574120 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk134 :
    scan (bucketHit table5) (downCost.drop 10) 3 36124100 3451097 = false := by
  change scan (bucketHit table5) (9123023 :: downCost.drop 11) 3 36124100 3451097 = false
  exact scan_reassemble (bucketHit table5) 9123023 (downCost.drop 11) 3 36124100 3451097
    (by decide) (by decide) checkDown5chunk132 checkDown5chunk133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk135 :
    scan (bucketHit table5) (downCost.drop 10) 2 28074328 11500869 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk136 :
    scan (bucketHit table5) (downCost.drop 9) 3 36124100 3451097 = false := by
  change scan (bucketHit table5) (8049772 :: downCost.drop 10) 3 36124100 3451097 = false
  exact scan_reassemble (bucketHit table5) 8049772 (downCost.drop 10) 3 36124100 3451097
    (by decide) (by decide) checkDown5chunk134 checkDown5chunk135

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk137 :
    scan (bucketHit table5) (downCost.drop 9) 2 28310264 11264933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk138 :
    scan (bucketHit table5) (downCost.drop 8) 3 36124100 3451097 = false := by
  change scan (bucketHit table5) (7813836 :: downCost.drop 9) 3 36124100 3451097 = false
  exact scan_reassemble (bucketHit table5) 7813836 (downCost.drop 9) 3 36124100 3451097
    (by decide) (by decide) checkDown5chunk136 checkDown5chunk137

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk139 :
    scan (bucketHit table5) (downCost.drop 8) 2 28804641 10770556 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk140 :
    scan (bucketHit table5) (downCost.drop 7) 3 36124100 3451097 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 3 36124100 3451097 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 3 36124100 3451097
    (by decide) (by decide) checkDown5chunk138 checkDown5chunk139

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk141 :
    scan (bucketHit table5) (downCost.drop 8) 2 29063394 10511803 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk142 :
    scan (bucketHit table5) (downCost.drop 8) 1 21743935 17831262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk143 :
    scan (bucketHit table5) (downCost.drop 7) 2 29063394 10511803 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 29063394 10511803 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 29063394 10511803
    (by decide) (by decide) checkDown5chunk141 checkDown5chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk144 :
    scan (bucketHit table5) (downCost.drop 6) 3 36124100 3451097 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 3 36124100 3451097 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 3 36124100 3451097
    (by decide) (by decide) checkDown5chunk140 checkDown5chunk143

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk145 :
    scan (bucketHit table5) (downCost.drop 8) 2 30787895 8787302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk146 :
    scan (bucketHit table5) (downCost.drop 8) 1 23468436 16106761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk147 :
    scan (bucketHit table5) (downCost.drop 7) 2 30787895 8787302 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 30787895 8787302 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 30787895 8787302
    (by decide) (by decide) checkDown5chunk145 checkDown5chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk148 :
    scan (bucketHit table5) (downCost.drop 7) 1 23727189 15848008 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk149 :
    scan (bucketHit table5) (downCost.drop 6) 2 30787895 8787302 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 30787895 8787302 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 30787895 8787302
    (by decide) (by decide) checkDown5chunk147 checkDown5chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk150 :
    scan (bucketHit table5) (downCost.drop 5) 3 36124100 3451097 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 3 36124100 3451097 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 3 36124100 3451097
    (by decide) (by decide) checkDown5chunk144 checkDown5chunk149

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk151 :
    scan (bucketHit table5) (downCost.drop 8) 2 32833120 6742077 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk152 :
    scan (bucketHit table5) (downCost.drop 8) 1 25513661 14061536 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk153 :
    scan (bucketHit table5) (downCost.drop 7) 2 32833120 6742077 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 32833120 6742077 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 32833120 6742077
    (by decide) (by decide) checkDown5chunk151 checkDown5chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk154 :
    scan (bucketHit table5) (downCost.drop 7) 1 25772414 13802783 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk155 :
    scan (bucketHit table5) (downCost.drop 6) 2 32833120 6742077 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 32833120 6742077 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 32833120 6742077
    (by decide) (by decide) checkDown5chunk153 checkDown5chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk156 :
    scan (bucketHit table5) (downCost.drop 6) 1 27496915 12078282 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk157 :
    scan (bucketHit table5) (downCost.drop 5) 2 32833120 6742077 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 2 32833120 6742077 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 2 32833120 6742077
    (by decide) (by decide) checkDown5chunk155 checkDown5chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk158 :
    scan (bucketHit table5) (downCost.drop 4) 3 36124100 3451097 = false := by
  change scan (bucketHit table5) (3290980 :: downCost.drop 5) 3 36124100 3451097 = false
  exact scan_reassemble (bucketHit table5) 3290980 (downCost.drop 5) 3 36124100 3451097
    (by decide) (by decide) checkDown5chunk150 checkDown5chunk157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk159 :
    scan (bucketHit table5) (downCost.drop 8) 2 33592555 5982642 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk160 :
    scan (bucketHit table5) (downCost.drop 8) 1 26273096 13302101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk161 :
    scan (bucketHit table5) (downCost.drop 7) 2 33592555 5982642 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 33592555 5982642 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 33592555 5982642
    (by decide) (by decide) checkDown5chunk159 checkDown5chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk162 :
    scan (bucketHit table5) (downCost.drop 7) 1 26531849 13043348 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk163 :
    scan (bucketHit table5) (downCost.drop 6) 2 33592555 5982642 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 33592555 5982642 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 33592555 5982642
    (by decide) (by decide) checkDown5chunk161 checkDown5chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk164 :
    scan (bucketHit table5) (downCost.drop 6) 1 28256350 11318847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk165 :
    scan (bucketHit table5) (downCost.drop 5) 2 33592555 5982642 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 2 33592555 5982642 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 2 33592555 5982642
    (by decide) (by decide) checkDown5chunk163 checkDown5chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk166 :
    scan (bucketHit table5) (downCost.drop 5) 1 30301575 9273622 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk167 :
    scan (bucketHit table5) (downCost.drop 4) 2 33592555 5982642 = false := by
  change scan (bucketHit table5) (3290980 :: downCost.drop 5) 2 33592555 5982642 = false
  exact scan_reassemble (bucketHit table5) 3290980 (downCost.drop 5) 2 33592555 5982642
    (by decide) (by decide) checkDown5chunk165 checkDown5chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk168 :
    scan (bucketHit table5) (downCost.drop 3) 3 36124100 3451097 = false := by
  change scan (bucketHit table5) (2531545 :: downCost.drop 4) 3 36124100 3451097 = false
  exact scan_reassemble (bucketHit table5) 2531545 (downCost.drop 4) 3 36124100 3451097
    (by decide) (by decide) checkDown5chunk158 checkDown5chunk167

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk169 :
    scan (bucketHit table5) (downCost.drop 2) 4 38260559 1314638 = false := by
  change scan (bucketHit table5) (2136459 :: downCost.drop 3) 4 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 2136459 (downCost.drop 3) 4 38260559 1314638
    (by decide) (by decide) checkDown5chunk129 checkDown5chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk170 :
    scan (bucketHit table5) (downCost.drop 1) 5 39575197 0 = false := by
  change scan (bucketHit table5) (1314638 :: downCost.drop 2) 5 39575197 0 = false
  exact scan_reassemble (bucketHit table5) 1314638 (downCost.drop 2) 5 39575197 0
    (by decide) (by decide) checkDown5chunk72 checkDown5chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk171 :
    scan (bucketHit table5) (downCost.drop 7) 4 39575197 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk172 :
    scan (bucketHit table5) (downCost.drop 8) 3 32514491 7060706 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk173 :
    scan (bucketHit table5) (downCost.drop 8) 2 25195032 14380165 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk174 :
    scan (bucketHit table5) (downCost.drop 7) 3 32514491 7060706 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 3 32514491 7060706 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 3 32514491 7060706
    (by decide) (by decide) checkDown5chunk172 checkDown5chunk173

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk175 :
    scan (bucketHit table5) (downCost.drop 6) 4 39575197 0 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 4 39575197 0 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 4 39575197 0
    (by decide) (by decide) checkDown5chunk171 checkDown5chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk176 :
    scan (bucketHit table5) (downCost.drop 10) 3 34238992 5336205 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk177 :
    scan (bucketHit table5) (downCost.drop 10) 2 26189220 13385977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk178 :
    scan (bucketHit table5) (downCost.drop 9) 3 34238992 5336205 = false := by
  change scan (bucketHit table5) (8049772 :: downCost.drop 10) 3 34238992 5336205 = false
  exact scan_reassemble (bucketHit table5) 8049772 (downCost.drop 10) 3 34238992 5336205
    (by decide) (by decide) checkDown5chunk176 checkDown5chunk177

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk179 :
    scan (bucketHit table5) (downCost.drop 9) 2 26425156 13150041 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk180 :
    scan (bucketHit table5) (downCost.drop 8) 3 34238992 5336205 = false := by
  change scan (bucketHit table5) (7813836 :: downCost.drop 9) 3 34238992 5336205 = false
  exact scan_reassemble (bucketHit table5) 7813836 (downCost.drop 9) 3 34238992 5336205
    (by decide) (by decide) checkDown5chunk178 checkDown5chunk179

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk181 :
    scan (bucketHit table5) (downCost.drop 8) 2 26919533 12655664 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk182 :
    scan (bucketHit table5) (downCost.drop 7) 3 34238992 5336205 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 3 34238992 5336205 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 3 34238992 5336205
    (by decide) (by decide) checkDown5chunk180 checkDown5chunk181

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk183 :
    scan (bucketHit table5) (downCost.drop 7) 2 27178286 12396911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk184 :
    scan (bucketHit table5) (downCost.drop 6) 3 34238992 5336205 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 3 34238992 5336205 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 3 34238992 5336205
    (by decide) (by decide) checkDown5chunk182 checkDown5chunk183

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk185 :
    scan (bucketHit table5) (downCost.drop 5) 4 39575197 0 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 4 39575197 0 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 4 39575197 0
    (by decide) (by decide) checkDown5chunk175 checkDown5chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk186 :
    scan (bucketHit table5) (downCost.drop 12) 3 36284217 3290980 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk187 :
    scan (bucketHit table5) (downCost.drop 12) 2 26966788 12608409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk188 :
    scan (bucketHit table5) (downCost.drop 11) 3 36284217 3290980 = false := by
  change scan (bucketHit table5) (9317429 :: downCost.drop 12) 3 36284217 3290980 = false
  exact scan_reassemble (bucketHit table5) 9317429 (downCost.drop 12) 3 36284217 3290980
    (by decide) (by decide) checkDown5chunk186 checkDown5chunk187

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk189 :
    scan (bucketHit table5) (downCost.drop 11) 2 27161194 12414003 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk190 :
    scan (bucketHit table5) (downCost.drop 10) 3 36284217 3290980 = false := by
  change scan (bucketHit table5) (9123023 :: downCost.drop 11) 3 36284217 3290980 = false
  exact scan_reassemble (bucketHit table5) 9123023 (downCost.drop 11) 3 36284217 3290980
    (by decide) (by decide) checkDown5chunk188 checkDown5chunk189

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk191 :
    scan (bucketHit table5) (downCost.drop 10) 2 28234445 11340752 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk192 :
    scan (bucketHit table5) (downCost.drop 9) 3 36284217 3290980 = false := by
  change scan (bucketHit table5) (8049772 :: downCost.drop 10) 3 36284217 3290980 = false
  exact scan_reassemble (bucketHit table5) 8049772 (downCost.drop 10) 3 36284217 3290980
    (by decide) (by decide) checkDown5chunk190 checkDown5chunk191

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk193 :
    scan (bucketHit table5) (downCost.drop 9) 2 28470381 11104816 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk194 :
    scan (bucketHit table5) (downCost.drop 8) 3 36284217 3290980 = false := by
  change scan (bucketHit table5) (7813836 :: downCost.drop 9) 3 36284217 3290980 = false
  exact scan_reassemble (bucketHit table5) 7813836 (downCost.drop 9) 3 36284217 3290980
    (by decide) (by decide) checkDown5chunk192 checkDown5chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk195 :
    scan (bucketHit table5) (downCost.drop 8) 2 28964758 10610439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk196 :
    scan (bucketHit table5) (downCost.drop 7) 3 36284217 3290980 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 3 36284217 3290980 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 3 36284217 3290980
    (by decide) (by decide) checkDown5chunk194 checkDown5chunk195

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk197 :
    scan (bucketHit table5) (downCost.drop 8) 2 29223511 10351686 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk198 :
    scan (bucketHit table5) (downCost.drop 8) 1 21904052 17671145 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk199 :
    scan (bucketHit table5) (downCost.drop 7) 2 29223511 10351686 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 29223511 10351686 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 29223511 10351686
    (by decide) (by decide) checkDown5chunk197 checkDown5chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk200 :
    scan (bucketHit table5) (downCost.drop 6) 3 36284217 3290980 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 3 36284217 3290980 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 3 36284217 3290980
    (by decide) (by decide) checkDown5chunk196 checkDown5chunk199

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk201 :
    scan (bucketHit table5) (downCost.drop 8) 2 30948012 8627185 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk202 :
    scan (bucketHit table5) (downCost.drop 8) 1 23628553 15946644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk203 :
    scan (bucketHit table5) (downCost.drop 7) 2 30948012 8627185 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 30948012 8627185 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 30948012 8627185
    (by decide) (by decide) checkDown5chunk201 checkDown5chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk204 :
    scan (bucketHit table5) (downCost.drop 7) 1 23887306 15687891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk205 :
    scan (bucketHit table5) (downCost.drop 6) 2 30948012 8627185 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 30948012 8627185 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 30948012 8627185
    (by decide) (by decide) checkDown5chunk203 checkDown5chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk206 :
    scan (bucketHit table5) (downCost.drop 5) 3 36284217 3290980 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 3 36284217 3290980 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 3 36284217 3290980
    (by decide) (by decide) checkDown5chunk200 checkDown5chunk205

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk207 :
    scan (bucketHit table5) (downCost.drop 4) 4 39575197 0 = false := by
  change scan (bucketHit table5) (3290980 :: downCost.drop 5) 4 39575197 0 = false
  exact scan_reassemble (bucketHit table5) 3290980 (downCost.drop 5) 4 39575197 0
    (by decide) (by decide) checkDown5chunk185 checkDown5chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk208 :
    scan (bucketHit table5) (downCost.drop 13) 3 37043652 2531545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk209 :
    scan (bucketHit table5) (downCost.drop 13) 2 27180887 12394310 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk210 :
    scan (bucketHit table5) (downCost.drop 12) 3 37043652 2531545 = false := by
  change scan (bucketHit table5) (9862765 :: downCost.drop 13) 3 37043652 2531545 = false
  exact scan_reassemble (bucketHit table5) 9862765 (downCost.drop 13) 3 37043652 2531545
    (by decide) (by decide) checkDown5chunk208 checkDown5chunk209

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk211 :
    scan (bucketHit table5) (downCost.drop 12) 2 27726223 11848974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk212 :
    scan (bucketHit table5) (downCost.drop 11) 3 37043652 2531545 = false := by
  change scan (bucketHit table5) (9317429 :: downCost.drop 12) 3 37043652 2531545 = false
  exact scan_reassemble (bucketHit table5) 9317429 (downCost.drop 12) 3 37043652 2531545
    (by decide) (by decide) checkDown5chunk210 checkDown5chunk211

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk213 :
    scan (bucketHit table5) (downCost.drop 11) 2 27920629 11654568 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk214 :
    scan (bucketHit table5) (downCost.drop 10) 3 37043652 2531545 = false := by
  change scan (bucketHit table5) (9123023 :: downCost.drop 11) 3 37043652 2531545 = false
  exact scan_reassemble (bucketHit table5) 9123023 (downCost.drop 11) 3 37043652 2531545
    (by decide) (by decide) checkDown5chunk212 checkDown5chunk213

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk215 :
    scan (bucketHit table5) (downCost.drop 10) 2 28993880 10581317 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk216 :
    scan (bucketHit table5) (downCost.drop 9) 3 37043652 2531545 = false := by
  change scan (bucketHit table5) (8049772 :: downCost.drop 10) 3 37043652 2531545 = false
  exact scan_reassemble (bucketHit table5) 8049772 (downCost.drop 10) 3 37043652 2531545
    (by decide) (by decide) checkDown5chunk214 checkDown5chunk215

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk217 :
    scan (bucketHit table5) (downCost.drop 9) 2 29229816 10345381 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk218 :
    scan (bucketHit table5) (downCost.drop 8) 3 37043652 2531545 = false := by
  change scan (bucketHit table5) (7813836 :: downCost.drop 9) 3 37043652 2531545 = false
  exact scan_reassemble (bucketHit table5) 7813836 (downCost.drop 9) 3 37043652 2531545
    (by decide) (by decide) checkDown5chunk216 checkDown5chunk217

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk219 :
    scan (bucketHit table5) (downCost.drop 8) 2 29724193 9851004 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk220 :
    scan (bucketHit table5) (downCost.drop 7) 3 37043652 2531545 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 3 37043652 2531545 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 3 37043652 2531545
    (by decide) (by decide) checkDown5chunk218 checkDown5chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk221 :
    scan (bucketHit table5) (downCost.drop 8) 2 29982946 9592251 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk222 :
    scan (bucketHit table5) (downCost.drop 8) 1 22663487 16911710 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk223 :
    scan (bucketHit table5) (downCost.drop 7) 2 29982946 9592251 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 29982946 9592251 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 29982946 9592251
    (by decide) (by decide) checkDown5chunk221 checkDown5chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk224 :
    scan (bucketHit table5) (downCost.drop 6) 3 37043652 2531545 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 3 37043652 2531545 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 3 37043652 2531545
    (by decide) (by decide) checkDown5chunk220 checkDown5chunk223

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk225 :
    scan (bucketHit table5) (downCost.drop 8) 2 31707447 7867750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk226 :
    scan (bucketHit table5) (downCost.drop 8) 1 24387988 15187209 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk227 :
    scan (bucketHit table5) (downCost.drop 7) 2 31707447 7867750 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 31707447 7867750 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 31707447 7867750
    (by decide) (by decide) checkDown5chunk225 checkDown5chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk228 :
    scan (bucketHit table5) (downCost.drop 7) 1 24646741 14928456 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk229 :
    scan (bucketHit table5) (downCost.drop 6) 2 31707447 7867750 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 31707447 7867750 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 31707447 7867750
    (by decide) (by decide) checkDown5chunk227 checkDown5chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk230 :
    scan (bucketHit table5) (downCost.drop 5) 3 37043652 2531545 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 3 37043652 2531545 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 3 37043652 2531545
    (by decide) (by decide) checkDown5chunk224 checkDown5chunk229

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk231 :
    scan (bucketHit table5) (downCost.drop 8) 2 33752672 5822525 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk232 :
    scan (bucketHit table5) (downCost.drop 8) 1 26433213 13141984 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk233 :
    scan (bucketHit table5) (downCost.drop 7) 2 33752672 5822525 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 33752672 5822525 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 33752672 5822525
    (by decide) (by decide) checkDown5chunk231 checkDown5chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk234 :
    scan (bucketHit table5) (downCost.drop 7) 1 26691966 12883231 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk235 :
    scan (bucketHit table5) (downCost.drop 6) 2 33752672 5822525 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 33752672 5822525 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 33752672 5822525
    (by decide) (by decide) checkDown5chunk233 checkDown5chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk236 :
    scan (bucketHit table5) (downCost.drop 6) 1 28416467 11158730 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk237 :
    scan (bucketHit table5) (downCost.drop 5) 2 33752672 5822525 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 2 33752672 5822525 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 2 33752672 5822525
    (by decide) (by decide) checkDown5chunk235 checkDown5chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk238 :
    scan (bucketHit table5) (downCost.drop 4) 3 37043652 2531545 = false := by
  change scan (bucketHit table5) (3290980 :: downCost.drop 5) 3 37043652 2531545 = false
  exact scan_reassemble (bucketHit table5) 3290980 (downCost.drop 5) 3 37043652 2531545
    (by decide) (by decide) checkDown5chunk230 checkDown5chunk237

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk239 :
    scan (bucketHit table5) (downCost.drop 3) 4 39575197 0 = false := by
  change scan (bucketHit table5) (2531545 :: downCost.drop 4) 4 39575197 0 = false
  exact scan_reassemble (bucketHit table5) 2531545 (downCost.drop 4) 4 39575197 0
    (by decide) (by decide) checkDown5chunk207 checkDown5chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk240 :
    scan (bucketHit table5) (downCost.drop 14) 3 37438738 2136459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk241 :
    scan (bucketHit table5) (downCost.drop 14) 2 27084520 12490677 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk242 :
    scan (bucketHit table5) (downCost.drop 13) 3 37438738 2136459 = false := by
  change scan (bucketHit table5) (10354218 :: downCost.drop 14) 3 37438738 2136459 = false
  exact scan_reassemble (bucketHit table5) 10354218 (downCost.drop 14) 3 37438738 2136459
    (by decide) (by decide) checkDown5chunk240 checkDown5chunk241

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk243 :
    scan (bucketHit table5) (downCost.drop 13) 2 27575973 11999224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk244 :
    scan (bucketHit table5) (downCost.drop 12) 3 37438738 2136459 = false := by
  change scan (bucketHit table5) (9862765 :: downCost.drop 13) 3 37438738 2136459 = false
  exact scan_reassemble (bucketHit table5) 9862765 (downCost.drop 13) 3 37438738 2136459
    (by decide) (by decide) checkDown5chunk242 checkDown5chunk243

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk245 :
    scan (bucketHit table5) (downCost.drop 12) 2 28121309 11453888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk246 :
    scan (bucketHit table5) (downCost.drop 11) 3 37438738 2136459 = false := by
  change scan (bucketHit table5) (9317429 :: downCost.drop 12) 3 37438738 2136459 = false
  exact scan_reassemble (bucketHit table5) 9317429 (downCost.drop 12) 3 37438738 2136459
    (by decide) (by decide) checkDown5chunk244 checkDown5chunk245

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk247 :
    scan (bucketHit table5) (downCost.drop 11) 2 28315715 11259482 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk248 :
    scan (bucketHit table5) (downCost.drop 10) 3 37438738 2136459 = false := by
  change scan (bucketHit table5) (9123023 :: downCost.drop 11) 3 37438738 2136459 = false
  exact scan_reassemble (bucketHit table5) 9123023 (downCost.drop 11) 3 37438738 2136459
    (by decide) (by decide) checkDown5chunk246 checkDown5chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk249 :
    scan (bucketHit table5) (downCost.drop 10) 2 29388966 10186231 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk250 :
    scan (bucketHit table5) (downCost.drop 9) 3 37438738 2136459 = false := by
  change scan (bucketHit table5) (8049772 :: downCost.drop 10) 3 37438738 2136459 = false
  exact scan_reassemble (bucketHit table5) 8049772 (downCost.drop 10) 3 37438738 2136459
    (by decide) (by decide) checkDown5chunk248 checkDown5chunk249

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk251 :
    scan (bucketHit table5) (downCost.drop 9) 2 29624902 9950295 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk252 :
    scan (bucketHit table5) (downCost.drop 8) 3 37438738 2136459 = false := by
  change scan (bucketHit table5) (7813836 :: downCost.drop 9) 3 37438738 2136459 = false
  exact scan_reassemble (bucketHit table5) 7813836 (downCost.drop 9) 3 37438738 2136459
    (by decide) (by decide) checkDown5chunk250 checkDown5chunk251

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk253 :
    scan (bucketHit table5) (downCost.drop 8) 2 30119279 9455918 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk254 :
    scan (bucketHit table5) (downCost.drop 7) 3 37438738 2136459 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 3 37438738 2136459 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 3 37438738 2136459
    (by decide) (by decide) checkDown5chunk252 checkDown5chunk253

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk255 :
    scan (bucketHit table5) (downCost.drop 8) 2 30378032 9197165 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk256 :
    scan (bucketHit table5) (downCost.drop 8) 1 23058573 16516624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk257 :
    scan (bucketHit table5) (downCost.drop 7) 2 30378032 9197165 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 30378032 9197165 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 30378032 9197165
    (by decide) (by decide) checkDown5chunk255 checkDown5chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk258 :
    scan (bucketHit table5) (downCost.drop 6) 3 37438738 2136459 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 3 37438738 2136459 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 3 37438738 2136459
    (by decide) (by decide) checkDown5chunk254 checkDown5chunk257

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk259 :
    scan (bucketHit table5) (downCost.drop 8) 2 32102533 7472664 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk260 :
    scan (bucketHit table5) (downCost.drop 8) 1 24783074 14792123 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk261 :
    scan (bucketHit table5) (downCost.drop 7) 2 32102533 7472664 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 32102533 7472664 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 32102533 7472664
    (by decide) (by decide) checkDown5chunk259 checkDown5chunk260

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk262 :
    scan (bucketHit table5) (downCost.drop 7) 1 25041827 14533370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk263 :
    scan (bucketHit table5) (downCost.drop 6) 2 32102533 7472664 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 32102533 7472664 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 32102533 7472664
    (by decide) (by decide) checkDown5chunk261 checkDown5chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk264 :
    scan (bucketHit table5) (downCost.drop 5) 3 37438738 2136459 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 3 37438738 2136459 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 3 37438738 2136459
    (by decide) (by decide) checkDown5chunk258 checkDown5chunk263

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk265 :
    scan (bucketHit table5) (downCost.drop 8) 2 34147758 5427439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk266 :
    scan (bucketHit table5) (downCost.drop 8) 1 26828299 12746898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk267 :
    scan (bucketHit table5) (downCost.drop 7) 2 34147758 5427439 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 34147758 5427439 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 34147758 5427439
    (by decide) (by decide) checkDown5chunk265 checkDown5chunk266

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk268 :
    scan (bucketHit table5) (downCost.drop 7) 1 27087052 12488145 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk269 :
    scan (bucketHit table5) (downCost.drop 6) 2 34147758 5427439 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 34147758 5427439 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 34147758 5427439
    (by decide) (by decide) checkDown5chunk267 checkDown5chunk268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk270 :
    scan (bucketHit table5) (downCost.drop 6) 1 28811553 10763644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk271 :
    scan (bucketHit table5) (downCost.drop 5) 2 34147758 5427439 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 2 34147758 5427439 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 2 34147758 5427439
    (by decide) (by decide) checkDown5chunk269 checkDown5chunk270

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk272 :
    scan (bucketHit table5) (downCost.drop 4) 3 37438738 2136459 = false := by
  change scan (bucketHit table5) (3290980 :: downCost.drop 5) 3 37438738 2136459 = false
  exact scan_reassemble (bucketHit table5) 3290980 (downCost.drop 5) 3 37438738 2136459
    (by decide) (by decide) checkDown5chunk264 checkDown5chunk271

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk273 :
    scan (bucketHit table5) (downCost.drop 8) 2 34907193 4668004 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk274 :
    scan (bucketHit table5) (downCost.drop 8) 1 27587734 11987463 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk275 :
    scan (bucketHit table5) (downCost.drop 7) 2 34907193 4668004 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 34907193 4668004 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 34907193 4668004
    (by decide) (by decide) checkDown5chunk273 checkDown5chunk274

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk276 :
    scan (bucketHit table5) (downCost.drop 7) 1 27846487 11728710 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk277 :
    scan (bucketHit table5) (downCost.drop 6) 2 34907193 4668004 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 34907193 4668004 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 34907193 4668004
    (by decide) (by decide) checkDown5chunk275 checkDown5chunk276

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk278 :
    scan (bucketHit table5) (downCost.drop 6) 1 29570988 10004209 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk279 :
    scan (bucketHit table5) (downCost.drop 5) 2 34907193 4668004 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 2 34907193 4668004 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 2 34907193 4668004
    (by decide) (by decide) checkDown5chunk277 checkDown5chunk278

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk280 :
    scan (bucketHit table5) (downCost.drop 5) 1 31616213 7958984 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk281 :
    scan (bucketHit table5) (downCost.drop 4) 2 34907193 4668004 = false := by
  change scan (bucketHit table5) (3290980 :: downCost.drop 5) 2 34907193 4668004 = false
  exact scan_reassemble (bucketHit table5) 3290980 (downCost.drop 5) 2 34907193 4668004
    (by decide) (by decide) checkDown5chunk279 checkDown5chunk280

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk282 :
    scan (bucketHit table5) (downCost.drop 3) 3 37438738 2136459 = false := by
  change scan (bucketHit table5) (2531545 :: downCost.drop 4) 3 37438738 2136459 = false
  exact scan_reassemble (bucketHit table5) 2531545 (downCost.drop 4) 3 37438738 2136459
    (by decide) (by decide) checkDown5chunk272 checkDown5chunk281

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk283 :
    scan (bucketHit table5) (downCost.drop 2) 4 39575197 0 = false := by
  change scan (bucketHit table5) (2136459 :: downCost.drop 3) 4 39575197 0 = false
  exact scan_reassemble (bucketHit table5) 2136459 (downCost.drop 3) 4 39575197 0
    (by decide) (by decide) checkDown5chunk239 checkDown5chunk282

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk284 :
    scan (bucketHit table5) (downCost.drop 16) 3 38260559 1314638 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk285 :
    scan (bucketHit table5) (downCost.drop 16) 2 27197078 12378119 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk286 :
    scan (bucketHit table5) (downCost.drop 15) 3 38260559 1314638 = false := by
  change scan (bucketHit table5) (11063481 :: downCost.drop 16) 3 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 11063481 (downCost.drop 16) 3 38260559 1314638
    (by decide) (by decide) checkDown5chunk284 checkDown5chunk285

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk287 :
    scan (bucketHit table5) (downCost.drop 15) 2 27606822 11968375 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk288 :
    scan (bucketHit table5) (downCost.drop 14) 3 38260559 1314638 = false := by
  change scan (bucketHit table5) (10653737 :: downCost.drop 15) 3 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 10653737 (downCost.drop 15) 3 38260559 1314638
    (by decide) (by decide) checkDown5chunk286 checkDown5chunk287

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk289 :
    scan (bucketHit table5) (downCost.drop 14) 2 27906341 11668856 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk290 :
    scan (bucketHit table5) (downCost.drop 13) 3 38260559 1314638 = false := by
  change scan (bucketHit table5) (10354218 :: downCost.drop 14) 3 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 10354218 (downCost.drop 14) 3 38260559 1314638
    (by decide) (by decide) checkDown5chunk288 checkDown5chunk289

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk291 :
    scan (bucketHit table5) (downCost.drop 13) 2 28397794 11177403 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk292 :
    scan (bucketHit table5) (downCost.drop 12) 3 38260559 1314638 = false := by
  change scan (bucketHit table5) (9862765 :: downCost.drop 13) 3 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 9862765 (downCost.drop 13) 3 38260559 1314638
    (by decide) (by decide) checkDown5chunk290 checkDown5chunk291

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk293 :
    scan (bucketHit table5) (downCost.drop 12) 2 28943130 10632067 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk294 :
    scan (bucketHit table5) (downCost.drop 11) 3 38260559 1314638 = false := by
  change scan (bucketHit table5) (9317429 :: downCost.drop 12) 3 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 9317429 (downCost.drop 12) 3 38260559 1314638
    (by decide) (by decide) checkDown5chunk292 checkDown5chunk293

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk295 :
    scan (bucketHit table5) (downCost.drop 11) 2 29137536 10437661 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk296 :
    scan (bucketHit table5) (downCost.drop 10) 3 38260559 1314638 = false := by
  change scan (bucketHit table5) (9123023 :: downCost.drop 11) 3 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 9123023 (downCost.drop 11) 3 38260559 1314638
    (by decide) (by decide) checkDown5chunk294 checkDown5chunk295

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk297 :
    scan (bucketHit table5) (downCost.drop 10) 2 30210787 9364410 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk298 :
    scan (bucketHit table5) (downCost.drop 9) 3 38260559 1314638 = false := by
  change scan (bucketHit table5) (8049772 :: downCost.drop 10) 3 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 8049772 (downCost.drop 10) 3 38260559 1314638
    (by decide) (by decide) checkDown5chunk296 checkDown5chunk297

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk299 :
    scan (bucketHit table5) (downCost.drop 9) 2 30446723 9128474 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk300 :
    scan (bucketHit table5) (downCost.drop 8) 3 38260559 1314638 = false := by
  change scan (bucketHit table5) (7813836 :: downCost.drop 9) 3 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 7813836 (downCost.drop 9) 3 38260559 1314638
    (by decide) (by decide) checkDown5chunk298 checkDown5chunk299

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk301 :
    scan (bucketHit table5) (downCost.drop 8) 2 30941100 8634097 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk302 :
    scan (bucketHit table5) (downCost.drop 7) 3 38260559 1314638 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 3 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 3 38260559 1314638
    (by decide) (by decide) checkDown5chunk300 checkDown5chunk301

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk303 :
    scan (bucketHit table5) (downCost.drop 8) 2 31199853 8375344 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk304 :
    scan (bucketHit table5) (downCost.drop 8) 1 23880394 15694803 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk305 :
    scan (bucketHit table5) (downCost.drop 7) 2 31199853 8375344 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 31199853 8375344 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 31199853 8375344
    (by decide) (by decide) checkDown5chunk303 checkDown5chunk304

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk306 :
    scan (bucketHit table5) (downCost.drop 6) 3 38260559 1314638 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 3 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 3 38260559 1314638
    (by decide) (by decide) checkDown5chunk302 checkDown5chunk305

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk307 :
    scan (bucketHit table5) (downCost.drop 8) 2 32924354 6650843 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk308 :
    scan (bucketHit table5) (downCost.drop 8) 1 25604895 13970302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk309 :
    scan (bucketHit table5) (downCost.drop 7) 2 32924354 6650843 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 32924354 6650843 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 32924354 6650843
    (by decide) (by decide) checkDown5chunk307 checkDown5chunk308

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk310 :
    scan (bucketHit table5) (downCost.drop 7) 1 25863648 13711549 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk311 :
    scan (bucketHit table5) (downCost.drop 6) 2 32924354 6650843 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 32924354 6650843 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 32924354 6650843
    (by decide) (by decide) checkDown5chunk309 checkDown5chunk310

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk312 :
    scan (bucketHit table5) (downCost.drop 5) 3 38260559 1314638 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 3 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 3 38260559 1314638
    (by decide) (by decide) checkDown5chunk306 checkDown5chunk311

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk313 :
    scan (bucketHit table5) (downCost.drop 8) 2 34969579 4605618 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk314 :
    scan (bucketHit table5) (downCost.drop 8) 1 27650120 11925077 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk315 :
    scan (bucketHit table5) (downCost.drop 7) 2 34969579 4605618 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 34969579 4605618 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 34969579 4605618
    (by decide) (by decide) checkDown5chunk313 checkDown5chunk314

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk316 :
    scan (bucketHit table5) (downCost.drop 7) 1 27908873 11666324 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk317 :
    scan (bucketHit table5) (downCost.drop 6) 2 34969579 4605618 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 34969579 4605618 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 34969579 4605618
    (by decide) (by decide) checkDown5chunk315 checkDown5chunk316

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk318 :
    scan (bucketHit table5) (downCost.drop 6) 1 29633374 9941823 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk319 :
    scan (bucketHit table5) (downCost.drop 5) 2 34969579 4605618 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 2 34969579 4605618 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 2 34969579 4605618
    (by decide) (by decide) checkDown5chunk317 checkDown5chunk318

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk320 :
    scan (bucketHit table5) (downCost.drop 4) 3 38260559 1314638 = false := by
  change scan (bucketHit table5) (3290980 :: downCost.drop 5) 3 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 3290980 (downCost.drop 5) 3 38260559 1314638
    (by decide) (by decide) checkDown5chunk312 checkDown5chunk319

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk321 :
    scan (bucketHit table5) (downCost.drop 8) 2 35729014 3846183 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk322 :
    scan (bucketHit table5) (downCost.drop 8) 1 28409555 11165642 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk323 :
    scan (bucketHit table5) (downCost.drop 7) 2 35729014 3846183 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 35729014 3846183 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 35729014 3846183
    (by decide) (by decide) checkDown5chunk321 checkDown5chunk322

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk324 :
    scan (bucketHit table5) (downCost.drop 7) 1 28668308 10906889 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk325 :
    scan (bucketHit table5) (downCost.drop 6) 2 35729014 3846183 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 35729014 3846183 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 35729014 3846183
    (by decide) (by decide) checkDown5chunk323 checkDown5chunk324

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk326 :
    scan (bucketHit table5) (downCost.drop 6) 1 30392809 9182388 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk327 :
    scan (bucketHit table5) (downCost.drop 5) 2 35729014 3846183 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 2 35729014 3846183 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 2 35729014 3846183
    (by decide) (by decide) checkDown5chunk325 checkDown5chunk326

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk328 :
    scan (bucketHit table5) (downCost.drop 5) 1 32438034 7137163 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk329 :
    scan (bucketHit table5) (downCost.drop 4) 2 35729014 3846183 = false := by
  change scan (bucketHit table5) (3290980 :: downCost.drop 5) 2 35729014 3846183 = false
  exact scan_reassemble (bucketHit table5) 3290980 (downCost.drop 5) 2 35729014 3846183
    (by decide) (by decide) checkDown5chunk327 checkDown5chunk328

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk330 :
    scan (bucketHit table5) (downCost.drop 3) 3 38260559 1314638 = false := by
  change scan (bucketHit table5) (2531545 :: downCost.drop 4) 3 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 2531545 (downCost.drop 4) 3 38260559 1314638
    (by decide) (by decide) checkDown5chunk320 checkDown5chunk329

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk331 :
    scan (bucketHit table5) (downCost.drop 8) 2 36124100 3451097 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk332 :
    scan (bucketHit table5) (downCost.drop 8) 1 28804641 10770556 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk333 :
    scan (bucketHit table5) (downCost.drop 7) 2 36124100 3451097 = false := by
  change scan (bucketHit table5) (7319459 :: downCost.drop 8) 2 36124100 3451097 = false
  exact scan_reassemble (bucketHit table5) 7319459 (downCost.drop 8) 2 36124100 3451097
    (by decide) (by decide) checkDown5chunk331 checkDown5chunk332

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk334 :
    scan (bucketHit table5) (downCost.drop 7) 1 29063394 10511803 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk335 :
    scan (bucketHit table5) (downCost.drop 6) 2 36124100 3451097 = false := by
  change scan (bucketHit table5) (7060706 :: downCost.drop 7) 2 36124100 3451097 = false
  exact scan_reassemble (bucketHit table5) 7060706 (downCost.drop 7) 2 36124100 3451097
    (by decide) (by decide) checkDown5chunk333 checkDown5chunk334

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk336 :
    scan (bucketHit table5) (downCost.drop 6) 1 30787895 8787302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk337 :
    scan (bucketHit table5) (downCost.drop 5) 2 36124100 3451097 = false := by
  change scan (bucketHit table5) (5336205 :: downCost.drop 6) 2 36124100 3451097 = false
  exact scan_reassemble (bucketHit table5) 5336205 (downCost.drop 6) 2 36124100 3451097
    (by decide) (by decide) checkDown5chunk335 checkDown5chunk336

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk338 :
    scan (bucketHit table5) (downCost.drop 5) 1 32833120 6742077 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk339 :
    scan (bucketHit table5) (downCost.drop 4) 2 36124100 3451097 = false := by
  change scan (bucketHit table5) (3290980 :: downCost.drop 5) 2 36124100 3451097 = false
  exact scan_reassemble (bucketHit table5) 3290980 (downCost.drop 5) 2 36124100 3451097
    (by decide) (by decide) checkDown5chunk337 checkDown5chunk338

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk340 :
    scan (bucketHit table5) (downCost.drop 4) 1 33592555 5982642 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk341 :
    scan (bucketHit table5) (downCost.drop 3) 2 36124100 3451097 = false := by
  change scan (bucketHit table5) (2531545 :: downCost.drop 4) 2 36124100 3451097 = false
  exact scan_reassemble (bucketHit table5) 2531545 (downCost.drop 4) 2 36124100 3451097
    (by decide) (by decide) checkDown5chunk339 checkDown5chunk340

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk342 :
    scan (bucketHit table5) (downCost.drop 2) 3 38260559 1314638 = false := by
  change scan (bucketHit table5) (2136459 :: downCost.drop 3) 3 38260559 1314638 = false
  exact scan_reassemble (bucketHit table5) 2136459 (downCost.drop 3) 3 38260559 1314638
    (by decide) (by decide) checkDown5chunk330 checkDown5chunk341

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5chunk343 :
    scan (bucketHit table5) (downCost.drop 1) 4 39575197 0 = false := by
  change scan (bucketHit table5) (1314638 :: downCost.drop 2) 4 39575197 0 = false
  exact scan_reassemble (bucketHit table5) 1314638 (downCost.drop 2) 4 39575197 0
    (by decide) (by decide) checkDown5chunk283 checkDown5chunk342

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5 :
    scan (bucketHit table5) (downCost.drop 0) 5 39575197 0 = false := by
  change scan (bucketHit table5) (0 :: downCost.drop 1) 5 39575197 0 = false
  exact scan_reassemble (bucketHit table5) 0 (downCost.drop 1) 5 39575197 0
    (by decide) (by decide) checkDown5chunk170 checkDown5chunk343

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=5) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    q ≠ 126065450 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 126065450 62122783 5 9273622 22547586 downCost upCost queries table5 downOrder upOrder qBound
  · exact floor ([0,1314638,2136459,2531545,3290980] : List ℕ).toFinset downCost.toFinset 5 3290980 9273622
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([460808,2942989,4581924,6339758,8222107] : List ℕ).toFinset upCost.toFinset 5 8222107 22547586
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp5
  · exact checkDown5
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

private def table6 : Array (List ℕ) := #[[17458781],[],[],[15913186,20088665],[],[],[18543070,21939839],[],[],[15313354],[],[],[],[],[24250020],[],[],[22704425,26101194],[],[],[],[],[],[],[],[],[],[],[],[16014727],[],[],[17865901],[],[],[],[],[17283801],[21256508,24653277],[],[20838114],[15358618,18026792],[],[],[17209792],[],[15700947],[],[],[17552121],[],[],[20182005],[16417984],[],[],[],[],[15835884],[],[],[17687058],[],[24343360],[],[15761875],[],[],[],[19997239],[16104204],[],[18451644,21848413],[],[],[24478297],[16526461,19923230],[],[16108067],[],[],[19341130],[],[],[17795535,21192304,22895443],[],[28639652],[],[],[],[15451958],[],[],[17003727,20400496],[],[],[],[],[27983543],[14660150],[],[],[],[],[],[16347618,19744387],[],[15929224,27191735],[],[],[],[],[],[19748250],[],[],[20508973,23905742],[],[20090579],[26535626],[],[],[18165396],[],[],[],[],[],[],[],[19434470,30696981],[15670449],[],[],[18300333],[16148987],[],[],[],[18642662],[],[],[],[15014340],[],[22461688],[],[15492878],[],[],[],[17986553],[],[23730762],[16158258],[],[],[21805579],[16257464,19654233],[],[],[],[22147908],[],[],[],[15502149],[],[],[],[],[],[],[],[22282845],[],[16716998],[],[],[14809547,18206316],[],[],[16660721],[],[],[26444200],[],[],[16060889],[],[],[],[],[],[],[],[],[25788091],[],[20222244],[],[],[],[],[17896399],[],[],[],[],[],[],[],[17552798],[15401452],[],[],[18031336],[],[],[],[18774327],[],[],[],[],[14745343,16448482],[],[22192691],[14902887,18299656],[],[],[],[],[],[],[],[],[],[],[21536582],[],[],[],[],[],[],[],[],[20744774],[],[],[19199179,22595948],[],[],[15969463],[],[]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp6 : scan (rejectedDemand queries 126065450 14609827 table6) upCost 6 47512956 0 = false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown6 : scan (bucketHit table6) downCost 6 30696981 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=6) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    q ≠ 126065450 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 126065450 62122783 6 14609827 31425802 downCost upCost queries table6 downOrder upOrder qBound
  · exact floor ([0,1314638,2136459,2531545,3290980,5336205] : List ℕ).toFinset downCost.toFinset 6 5336205 14609827
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([460808,2942989,4581924,6339758,8222107,8878216] : List ℕ).toFinset upCost.toFinset 6 8878216 31425802
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp6
  · exact checkDown6
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro q hq x y hx hy same part
  have cases : x.card=5 ∨ x.card=6 := by omega
  rcases cases with c5 | c6
  · exact row5 x y hx hy c5 (same.symm.trans c5) hq
  · exact row6 x y hx hy c6 (same.symm.trans c6) hq
end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := SparseExchangePoints.answer
