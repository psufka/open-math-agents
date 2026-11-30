import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib
import Mathlib.Tactic.Eval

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

def bucketHit (t : Array (List ℕ)) (q : ℕ) : Bool :=
  (t[q % 1021]?.getD []).contains q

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


private theorem scan_reassemble (hit : Nat → Bool) (x : Nat) (xs : List Nat) (k cap acc : Nat)
    (notZero : k ≠ 0) (enough : ¬ cap < k*x)
    (skipNoHit : scan hit xs k cap acc = false)
    (takeNoHit : scan hit xs (k-1) (cap-x) (acc+x) = false) :
    scan hit (x::xs) k cap acc = false := by
  rw [scan,if_neg notZero,if_neg enough,skipNoHit,takeNoHit] <;> rfl


private def downCost : List ℕ := [0,460808,1775446,2597267,2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893,75601084,81352677,89446643,93681496,102539710,114367759,116837373,129723944,132411344,140699922,146417781,155289836,167685426,174132387,177419440,184122539,205290708,220315550,228111025,244283731,252667298,265623175,292945058,297686297,342869855,358969263,387004331,404566435,422699094,428872213,447784652,480643305,501181736,522353146,529553166,551588596,574287245,589794634,597662289,646494914,689374140,698194471,716083718,743546803,771777435,781360657,840713652,861216957,892660769,935894595,992089751,1038811605,1099480304,1149872922,1188775279,1228644767,1255769566,1311348856,1354215641,1383365542]
private def queries : List ℕ := [216570283,220883324]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (·≤·) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (·≤·) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 140121294+80762030 := by decide +kernel

private def suggest (qs highs : List ℕ) (a : ℕ) : Array (List ℕ) := Id.run do
  let mut buckets : Array (List ℕ) := Array.replicate 1021 []
  for h in highs do
    for q in qs do
      if 140121294+h+a≤q then
        let d := q-140121294-h
        let k := d % 1021
        buckets := buckets.set! k (d :: buckets[k]!)
  return buckets

private theorem floor (u v : Finset ℕ) (j edge ans : ℕ)
    (shape : u.card=j) (val : (∑ i ∈ u,i)=ans)
    (inside : ∀ i∈u, i≤edge) (outside : ∀ i∈v\u, edge ≤ i)
    (s : Finset ℕ) (sub : s ⊆ v) (hc : s.card=j) :
    ans ≤ ∑ i ∈ s,i := by
  rw [← val]
  exact FourthRep.minimum_sum u s id edge inside
    (fun i hi => outside i (mem_sdiff.mpr ⟨sub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩))
    (by omega)



set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def table1 : Array (List ℕ) := eval% suggest queries [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893,75601084] 0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp1 : scan (rejectedDemand queries 140121294 0 table1) upCost 1 80762030 0 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown1 : scan (bucketHit table1) downCost 1 78279849 0 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem row1 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=1) (cy : y.card=1) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140121294+(∑ i ∈ x,i)+(∑ i ∈ y,i)) := by
  apply excludes 140121294 80762030 1 0 2482181 downCost upCost queries table1 downOrder upOrder qBound
  · exact floor ([0] : List ℕ).toFinset downCost.toFinset 1 0 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181] : List ℕ).toFinset upCost.toFinset 1 2482181 2482181
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp1
  · exact checkDown1
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def table2 : Array (List ℕ) := eval% suggest queries [6603297,8361131,10000066,10243480,10899589,11882415,12538524,12956918,13640249,14296358,14404835,14595853,15152370,16043770,16178707,16353687,16791305,17801604,18236036,18549139,18892145,19134882,19683953,20340062,20431488,20773817,21087597,22397391,22531651,23144926,24414000,24592843,25070109,25438312,27077247,27127438,27405303,28417691,28575355,28835081,29044238,29322890,30056626,30501500,30717430,30802072,31373539,31814460,32140435,32684421,33340530,33430868,33696809,33898269,34352918,34878785,35397859,35626320,35780618,36410247,36436727,36845776,37593311,37858164,38441390,38494056,38605699,39608832,39941973,40080325,40689508,41575823,41838159,42167661,42588211,43720508,43806596,44376617,44672020,45564430,46433946,47446779,47879253,47881863,48102888,48629398,48836034,48891641,50160217,50240852,50474969,50858632,50975450,51608134,51879787,52232803,52355669,52611910,52942441,53123849,53637621,53954829,54115152,54762784,54771261,55519970,56176079,56338181,56520618,56828590,57635971,58233408,58276507,58402967,58915340,59024042,59059076,59274906,59681325,60428860,60882331,61032740,61116405,61894719,62564322,62641611,62915089,63006554,63311857,63571198,63978528,64014365,64411372,64608602,65620990,65628527,65653300,67076444,67294369,67411134,67704799,67823979,69079998,69293483,69309984,69949592,70714802,70718933,71276975,71806491,72006921,72289363,72476767,72681793,73454838,73597799,73694181,74202373,74359116,74373172,74396074,75015225,75564790,75644689,75777990,76035009,76577178,77072554,77792843,78083265,78109921,78184885,78520471,78660987,79268006,79675192,79722200,80076912] 460808
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp2 : scan (rejectedDemand queries 140121294 460808 table2) upCost 2 80301222 0 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkDown2 : scan (bucketHit table2) downCost 2 74158733 0 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem row2 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=2) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140121294+(∑ i ∈ x,i)+(∑ i ∈ y,i)) := by
  apply excludes 140121294 80762030 2 460808 6603297 downCost upCost queries table2 downOrder upOrder qBound
  · exact floor ([0,460808] : List ℕ).toFinset downCost.toFinset 2 460808 460808
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116] : List ℕ).toFinset upCost.toFinset 2 4121116 6603297
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp2
  · exact checkDown2
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def table3 : Array (List ℕ) := eval% suggest queries [12482247,14364596,15020705,16122430,16778539,17078034,17761365,18417474,18525951,18660888,18835868,19273486,20283785,20299823,20474803,20718217,21031320,21374326,21922720,22057657,22166134,22357152,22670255,22822243,22913669,23013261,23255998,23569778,23805069,24114986,24461178,24552604,24771095,24879572,25013832,25208713,25562903,25627107,26219012,26310438,26518507,26652767,26653444,26896181,26966547,27075024,27266042,27552290,28101361,28276341,28535116,28713959,28848896,29023876,29191225,29559428,29609619,30158690,30292950,30471793,30814799,30906225,30949059,31057536,31248554,31317262,31526419,31562334,31805071,32354142,32538807,32696471,32831408,32956197,33006388,33010251,33199611,33284253,33444006,33855720,34296641,34454305,34622616,34838546,34888737,34923188,35067580,35166602,35201840,35494655,35544846,35822711,35913049,35935576,36178990,36336654,36380450,36596380,36805537,36835099,36992763,37084189,37252489,37360966,37461646,37551984,37740298,37817925,37880040,38019385,38108501,38262799,38474034,38563371,38892428,38918908,38999901,39050092,39134838,39219480,39309818,39327957,39518975,39575759,39747436,39797627,39901734,40075492,40231868,40340345,40531363,40557843,40757735,40966892,40976237,41087880,41101829,41192167,41245544,41276809,41505270,41659568,41714427,41848276,41979280,42091013,42114217,42289197,42315677,42424154,42562506,42615172,42640084,42724726,42726815,43159158,43171689,43296193,43387619,43472261,43729948,43737114,43815267,44043728,44058004,44063089,44171546,44198026,44320340,44373006,44484649,44607075,44810624,44827655,45070392,45263184,45353522,45354610,45487782,45619463,45696939,45820923,45959275,46010719,46101057,46202689,46255355,46275572,46288777,46366998,46568458,46709327,46858798,46911464,47023107,47154201,47320513,47370131,47454773,47548974,47703272,47841624,48026240,48046611,48068048,48332901,48359381,48450807,48467161,48497733,48793136,48916127,49080436,49106916,49337122,49515965,49599458,49685546,49928960,49993231,50083569,50255567,50349510,50361434,50364044,50416710,50528353,50550970,50555062,50585069,51005619,51111579,51164245,51373822,51531486,51567895,52000369,52002979,52050560,52137916,52224004,52279021,52312896,52433319,52612162,52642398,52750514,52957150,53012757,53062948,53089428,53325729,53340813,53457631,53498477,53758203,53760813,53981838,54090315,54195245,54246012,54281333,54361968,54508348,54510865,54714984,54770591,54837850,54851354,54979748,55094091,55096566,55146757,55258400,55424622,55640552,55643162,55729250,55864187,56039167,56119802,56296661,56299271,56353919,56390697,56437010,56476785,56594674,56597333,56652940,56733026,56737582,56854400,57046806,57063557,57244965,57253442,57309049,57342209,57487084,57758737,57921516,58002151,58075945,58234619,58236268,58353990,58356600,58490860,58577625,58619931,58658260,58736749,58820362,58821391,58892377,59002799,59104135,59276040,59310771,59366378,59369433,59392858,59641086,59801907,59833779,59994102,60025542,60116968,60297195,60373209,60459297,60549442,60552052,60641734,60650211,60703740,60715589,60758688,60773077,60814295,60885148,60949706,61029318,61333369,61359849,61397521,61398920,61450187,61506223,61541257,61561830,61716128,61757087,62055029,62082871,62163506,62217131,62354524,62372237,62397623,62524083,62532560,62707540,62781286,62830406,62898104,62911041,63036456,63086647,63145158,63180192,63364512,63417178,63514921,63528821,63598586,63645639,63802441,63937378,64099480,64112358,64155457,64278323,64281917,64376900,64429566,64531954,64534564,64549976,64589889,64755589,64794290,64865095,64902992,64938026,65003447,65046503,65123792,65153856,65237521,65245998,65282099,65397270,65488735,65544342,65560275,65612630,65794038,65877483,65994707,66015835,66037806,66053379,66307810,66460709,66625018,66650816,66676639,66685438,66693915,66761281,66762727,66785341,66812918,66820375,66893553,66995355,67036205,67090783,67127670,67332748,67432973,67441450,67442624,67511333,67628151,67692314,67773669,68098733,68099644,68103171,68110708,68135481,68190159,68260835,68443272,68520561,68532488,68643630,68729718,68751244,68794039,68846268,68877704,68885504,69008370,69190807,69299739,69390077,69450148,69498779,69533813,69558625,69595142,69656018,69742106,69749643,69776550,69857478,69893315,70156062,70186980,70290322,70306160,70312127,70325621,70402910,70487552,70607530,70767853,70837994,70903597,70946696,70981730,71059019,71073156,71197560,71332497,71357068,71415485,71423962,71499940,71507477,71532250,71585529,71729265,71739827,71775664,71792165,71825915,71945095,72172671,72351514,72369456,72369901,72395936,72431773,72804985,72828780,72955394,73026010,73039059,73116348,73173319,73196983,73201114,73382289,73389826,73414599,73431100,73481291,73552520,73583749,73702929,73759156,73786594,73814763,73817373,74038398,74045935,74070708,74288672,74453265,74489102,74564265,74564908,74771544,74835918,74837743,74886109,74929208,74958948,75055668,75083339,75163974,75172433,75188934,75234511,75311800,75398091,75466098,75493852,75568041,75585278,75676743,75711777,75828542,75898572,75901182,75927607,75937019,76079980,76095727,76122207,76128037,76176362,76241387,76334026,76410479,76531256,76593752,76597883,76648717,76684554,76802909,76841297,76855353,76910960,77071283,77081561,77155925,77278791,77497406,77535032,77543644,77551181,77575954,77685441,77710891,77718915,77727392,77769106,77815297,77885871,78046971,78126870,78168313,78179536,78260171,78291179,78298716,78323489,78476101,78480232,78494288,78517190] 2236254
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp3 : scan (rejectedDemand queries 140121294 2236254 table3) upCost 3 78525776 0 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk0 : scan (bucketHit table3) (downCost.drop 18) 3 68279783 0 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk1 : scan (bucketHit table3) (downCost.drop 18) 2 56390129 11889654 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down3Join2 : scan (bucketHit table3) (downCost.drop 17) 3 68279783 0 = false := by
  exact scan_reassemble (bucketHit table3) 11889654 (downCost.drop 18) 3 68279783 0
    (by decide) (by decide) Down3Chunk0 Down3Chunk1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk3 : scan (bucketHit table3) (downCost.drop 17) 2 56755494 11524289 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down3Join4 : scan (bucketHit table3) (downCost.drop 16) 3 68279783 0 = false := by
  exact scan_reassemble (bucketHit table3) 11524289 (downCost.drop 17) 3 68279783 0
    (by decide) (by decide) Down3Join2 Down3Chunk3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk5 : scan (bucketHit table3) (downCost.drop 16) 2 57165238 11114545 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down3Join6 : scan (bucketHit table3) (downCost.drop 15) 3 68279783 0 = false := by
  exact scan_reassemble (bucketHit table3) 11114545 (downCost.drop 16) 3 68279783 0
    (by decide) (by decide) Down3Join4 Down3Chunk5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk7 : scan (bucketHit table3) (downCost.drop 15) 2 57464757 10815026 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down3Join8 : scan (bucketHit table3) (downCost.drop 14) 3 68279783 0 = false := by
  exact scan_reassemble (bucketHit table3) 10815026 (downCost.drop 15) 3 68279783 0
    (by decide) (by decide) Down3Join6 Down3Chunk7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk9 : scan (bucketHit table3) (downCost.drop 14) 2 57956210 10323573 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down3Join10 : scan (bucketHit table3) (downCost.drop 13) 3 68279783 0 = false := by
  exact scan_reassemble (bucketHit table3) 10323573 (downCost.drop 14) 3 68279783 0
    (by decide) (by decide) Down3Join8 Down3Chunk9

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk11 : scan (bucketHit table3) (downCost.drop 13) 2 58501546 9778237 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down3Join12 : scan (bucketHit table3) (downCost.drop 12) 3 68279783 0 = false := by
  exact scan_reassemble (bucketHit table3) 9778237 (downCost.drop 13) 3 68279783 0
    (by decide) (by decide) Down3Join10 Down3Chunk11

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk13 : scan (bucketHit table3) (downCost.drop 12) 2 58695952 9583831 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down3Join14 : scan (bucketHit table3) (downCost.drop 11) 3 68279783 0 = false := by
  exact scan_reassemble (bucketHit table3) 9583831 (downCost.drop 12) 3 68279783 0
    (by decide) (by decide) Down3Join12 Down3Chunk13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk15 : scan (bucketHit table3) (downCost.drop 11) 2 59769203 8510580 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down3Join16 : scan (bucketHit table3) (downCost.drop 10) 3 68279783 0 = false := by
  exact scan_reassemble (bucketHit table3) 8510580 (downCost.drop 11) 3 68279783 0
    (by decide) (by decide) Down3Join14 Down3Chunk15

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk17 : scan (bucketHit table3) (downCost.drop 10) 2 60005139 8274644 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down3Join18 : scan (bucketHit table3) (downCost.drop 9) 3 68279783 0 = false := by
  exact scan_reassemble (bucketHit table3) 8274644 (downCost.drop 10) 3 68279783 0
    (by decide) (by decide) Down3Join16 Down3Chunk17

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk19 : scan (bucketHit table3) (downCost.drop 9) 2 60499516 7780267 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down3Join20 : scan (bucketHit table3) (downCost.drop 8) 3 68279783 0 = false := by
  exact scan_reassemble (bucketHit table3) 7780267 (downCost.drop 9) 3 68279783 0
    (by decide) (by decide) Down3Join18 Down3Chunk19

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk21 : scan (bucketHit table3) (downCost.drop 8) 2 60758269 7521514 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down3Join22 : scan (bucketHit table3) (downCost.drop 7) 3 68279783 0 = false := by
  exact scan_reassemble (bucketHit table3) 7521514 (downCost.drop 8) 3 68279783 0
    (by decide) (by decide) Down3Join20 Down3Chunk21

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk23 : scan (bucketHit table3) (downCost.drop 7) 2 62482770 5797013 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down3Join24 : scan (bucketHit table3) (downCost.drop 6) 3 68279783 0 = false := by
  exact scan_reassemble (bucketHit table3) 5797013 (downCost.drop 7) 3 68279783 0
    (by decide) (by decide) Down3Join22 Down3Chunk23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk25 : scan (bucketHit table3) (downCost.drop 6) 2 64527995 3751788 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down3Join26 : scan (bucketHit table3) (downCost.drop 5) 3 68279783 0 = false := by
  exact scan_reassemble (bucketHit table3) 3751788 (downCost.drop 6) 3 68279783 0
    (by decide) (by decide) Down3Join24 Down3Chunk25

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk27 : scan (bucketHit table3) (downCost.drop 5) 2 65287430 2992353 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down3Join28 : scan (bucketHit table3) (downCost.drop 4) 3 68279783 0 = false := by
  exact scan_reassemble (bucketHit table3) 2992353 (downCost.drop 5) 3 68279783 0
    (by decide) (by decide) Down3Join26 Down3Chunk27

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk29 : scan (bucketHit table3) (downCost.drop 4) 2 65682516 2597267 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down3Join30 : scan (bucketHit table3) (downCost.drop 3) 3 68279783 0 = false := by
  exact scan_reassemble (bucketHit table3) 2597267 (downCost.drop 4) 3 68279783 0
    (by decide) (by decide) Down3Join28 Down3Chunk29

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk31 : scan (bucketHit table3) (downCost.drop 3) 2 66504337 1775446 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down3Join32 : scan (bucketHit table3) (downCost.drop 2) 3 68279783 0 = false := by
  exact scan_reassemble (bucketHit table3) 1775446 (downCost.drop 3) 3 68279783 0
    (by decide) (by decide) Down3Join30 Down3Chunk31

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk33 : scan (bucketHit table3) (downCost.drop 2) 2 67818975 460808 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down3Join34 : scan (bucketHit table3) (downCost.drop 1) 3 68279783 0 = false := by
  exact scan_reassemble (bucketHit table3) 460808 (downCost.drop 2) 3 68279783 0
    (by decide) (by decide) Down3Join32 Down3Chunk33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down3Chunk35 : scan (bucketHit table3) (downCost.drop 1) 2 68279783 0 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem checkDown3 : scan (bucketHit table3) downCost 3 68279783 0 = false := by
  exact scan_reassemble (bucketHit table3) 0 (downCost.drop 1) 3 68279783 0
    (by decide) (by decide) Down3Join34 Down3Chunk35

set_option maxRecDepth 15000 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140121294+(∑ i ∈ x,i)+(∑ i ∈ y,i)) := by
  apply excludes 140121294 80762030 3 2236254 12482247 downCost upCost queries table3 downOrder upOrder qBound
  · exact floor ([0,460808,1775446] : List ℕ).toFinset downCost.toFinset 3 1775446 2236254
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950] : List ℕ).toFinset upCost.toFinset 3 5878950 12482247
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp3
  · exact checkDown3
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 15000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro x y hx hy same lower upper q hq
  have ranks : y.card=1 ∨ y.card=2 ∨ y.card=3 := by omega
  rcases ranks with rank1 | rank2 | rank3
  · exact row1 x y hx hy (same.trans rank1) rank1 hq
  · exact row2 x y hx hy (same.trans rank2) rank2 hq
  · exact row3 x y hx hy (same.trans rank3) rank3 hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := SparseExchangePoints.answer
