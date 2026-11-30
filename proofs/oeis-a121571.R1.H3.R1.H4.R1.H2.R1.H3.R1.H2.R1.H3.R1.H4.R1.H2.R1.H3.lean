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
private def table4 : Array (List ℕ) := eval% suggest queries [20243546,20899655,22782004,22956984,24404901,24539838,24839333,25152436,25495442,26178773,26287250,26597167,26943359,27034785,27253276,27690894,28045084,28236102,28701193,28792619,28892211,29000688,29134948,29135625,29448728,29684019,29748223,30340128,30431554,30583542,30758522,30774560,31017297,31087663,31196140,31331077,31506057,31673406,32222477,32397457,32532394,32640871,32775131,32953974,32970012,33144992,33296980,33388406,33431240,33730735,33980311,34044515,34279806,34414066,34592909,34727846,34836323,34935915,35027341,35070175,35178652,35313589,35438378,35488569,35492432,35683450,35926187,36037640,36475258,36693749,36785175,36936486,36952524,37127504,37131367,37320727,37370918,37405369,37441284,37549761,37684021,37976836,38027027,38233092,38417757,38575421,38576098,38710358,38818835,38889201,39009853,39078561,39188696,39287718,39322956,39323633,39474944,39566370,39665962,39734670,39943827,40034165,40222479,40300106,40457770,40501566,40717496,40767687,40771550,40946530,40956215,41045552,41113879,41205305,41373605,41423796,41482082,41532273,41617019,41701661,41791999,41861414,42001156,42057940,42215604,42229617,42279808,42383915,42684487,42714049,42828879,42871713,42963139,43013544,43040024,43171208,43239916,43255954,43306145,43340596,43430934,43449073,43484988,43584010,43619248,43674348,43696875,43727725,43758990,43918743,43987451,44141749,44196608,44330457,44352984,44461461,44596398,44754062,44771378,44797858,44878851,44929042,45013788,45097353,45122265,45206907,45208996,45222945,45313283,45366660,45397925,45501597,45626386,45641339,45676577,45778374,45780684,45869800,45954442,45969392,46212129,46219295,46235333,46297448,46410313,46436793,46525909,46545270,46653727,46680207,46761200,46811391,46845842,46855187,46966830,46980779,47071117,47089256,47124494,47280274,47292805,47309836,47417309,47467500,47508735,47558926,47593377,47727226,47745365,47835703,47836791,47858230,47936383,47969963,47993167,48101644,48164844,48179120,48215035,48292662,48303104,48319142,48441456,48492900,48494122,48519034,48583238,48605765,48728191,48737536,48757753,48849179,48948771,49006843,49038108,49050639,49175143,49191508,49266569,49384300,49393645,49474638,49475726,49505288,49608898,49609575,49662952,49694217,49740579,49802694,49852312,49922678,49936954,49942039,50031155,50050496,50076976,50131835,50185453,50222173,50323805,50376471,50396688,50486025,50488114,50508421,50550229,50689574,50706605,50815082,50841562,50932988,50949342,50979914,51032580,51057492,51142134,51144223,51232472,51233560,51275317,51441629,51491247,51498413,51562617,51575889,51576566,51589097,51670090,51720281,51805027,51819303,51824388,51889669,51980007,51998146,52081639,52134305,52147356,52154522,52167727,52189164,52245948,52454017,52475412,52480497,52565750,52571923,52588277,52588954,52737748,52790414,52831691,52898891,52902057,53010534,53024483,53033151,53037243,53114821,53199463,53201552,53228032,53249081,53427924,53458238,53487800,53582222,53637081,53646426,53720574,53770930,53772018,53862356,53905190,53946998,54013667,54036871,54050076,54114347,54204685,54211851,54238331,54329757,54376683,54470626,54482550,54485160,54518465,54532741,54537826,54620097,54649469,54672086,54672763,54706185,54761202,54784406,54795077,54915500,54959386,54985866,55081812,55094343,55126735,55216072,55232695,55285361,55310273,55394915,55494938,55545129,55571609,55652602,55737921,55787539,55807910,55829347,55872181,55962519,55966382,55980658,56094200,56120680,56171676,56228460,56240384,56242994,56259032,56295660,56400137,56407303,56434012,56464019,56485456,56554435,56677426,56728193,56733278,56750309,56763514,56841735,56868215,56884569,56990529,56993046,57043195,57184064,57210544,57252772,57277264,57333535,57410436,57446845,57461929,57497844,57578747,57619593,57628938,57740581,57754530,57844868,57879319,57881929,57929510,57933373,58016866,58023711,58102954,58122733,58125343,58157971,58178009,58211431,58289652,58312269,58316361,58346368,58367128,58491112,58500977,58521348,58629464,58631981,58766918,58778842,58781452,58834118,58836100,58872878,58891707,58925544,58941898,58945761,58958966,58968378,58972470,59076855,59135121,59215207,59219763,59267873,59292785,59336581,59377427,59379516,59528987,59545738,59581653,59761668,59764278,59791230,59811859,59824390,59948894,59969265,59985303,59990702,60040320,60074195,60124962,60160283,60240918,60373461,60389815,60403697,60417777,60420387,60467968,60511813,60558126,60696429,60715790,60716800,60718449,60730304,60774056,60824247,60836171,60838781,60850727,60858698,60973041,60975516,61003090,61025707,61029570,61059806,61102112,61137350,61167922,61218930,61259776,61303572,61374558,61430165,61463325,61480356,61519502,61522112,61586316,61608200,61743137,61758221,61848559,61851614,61875039,61915885,62006223,62007311,62042632,62123267,62175611,62178221,62269647,62272164,62284088,62315960,62355735,62473624,62475106,62476283,62477716,62507723,62531890,62599149,62611976,62612653,62663420,62698741,62741047,62753758,62779376,62855390,62857865,62908056,62925756,62928273,62941478,62942507,63019699,63031623,63034233,63086899,63123915,63132392,63185921,63187999,63221159,63225251,63255258,63296476,63397156,63431887,63487494,63490549,63511499,63513974,63564165,63675808,63800466,63815550,63842030,63881101,63923023,63932368,63954895,63973214,64044011,64057960,64060570,64115218,64146658,64198309,64201675,64232940,64235550,64238084,64355973,64456575,64494325,64498881,64537210,64565052,64615699,64670558,64673168,64699312,64720749,64771327,64808105,64824856,64836705,64854418,64879804,64894193,64935411,64983085,64985602,65006264,65012082,65014741,65070348,65103508,65150434,65154990,65189721,65245328,65248383,65263467,65271808,65312587,65380285,65454485,65480965,65518637,65520036,65568828,65571303,65627339,65662373,65680857,65682946,65733137,65759617,65837244,65899359,65904492,65995918,66011002,66115289,66117899,66127820,66168666,66176145,66203987,66252159,66284622,66338247,66338924,66419559,66428392,66431002,66493353,66581661,66582690,66594539,66637638,66652027,66653676,66693245,66760504,66764098,66771398,66774008,66828656,66865434,66902402,66908268,66911747,66951522,67014135,67016745,67019220,67032157,67037339,67069411,67072070,67127677,67154157,67181054,67207763,67212319,67237770,67238799,67276471,67329137,67347276,67385173,67420207,67440780,67485628,67521543,67538294,67563206,67595078,67636037,67649937,67719702,67728179,67764280,67766755,67783786,67786841,67816946,67961821,68026523,68042456,68058494,68094811,68219315,68220596,68233474,68251187,68276573,68310741,68313351,68359664,68399439,68403033,68411510,68476888,68498016,68519987,68534376,68550682,68575594,68653070,68655680,68660236,68709356,68711005,68777054,68789991,68790617,68876705,68915406,68965597,68966850,68969460,68986211,69024108,69059142,69094668,69107199,69121148,69132997,69158820,69167619,69176096,69211486,69231703,69243462,69244908,69264863,69267522,69295099,69296128,69302556,69323129,69367114,69403215,69407771,69477536,69518386,69524589,69609851,69665458,69681391,69733746,69750777,69814929,69816328,69844170,69867595,69915154,69923631,69924805,69978430,69979238,69993514,69998599,70110332,70115823,70133536,70157273,70158922,70174495,70255850,70276644,70308516,70410904,70413514,70428926,70468839,70500279,70542585,70580914,70581825,70591705,70634539,70659403,70672340,70743016,70744045,70746134,70771932,70797755,70815031,70847946,70882397,70906457,70925453,70934034,70941491,71002742,71014669,71024179,71026789,71116471,71124948,71125811,71161049,71178477,71198694,71211899,71233425,71247814,71276220,71289032,71290120,71315512,71328449,71359885,71367685,71406938,71423292,71453864,71490551,71491580,71504055,71562566,71563740,71632449,71672988,71749267,71756433,71781920,71834586,71872258,71873657,71894785,71916756,71932329,71946229,71980960,72015994,72036567,72039622,72063047,72077323,72138199,72190865,72219849,72224287,72231824,72293253,72295863,72311275,72339659,72381951,72472096,72503968,72516888,72529766,72555589,72564388,72572865,72626394,72638243,72641677,72664291,72691868,72695731,72699325,72764746,72772503,72794308,72807802,72846974,72872360,72885091,72915155,72949362,72951972,72967384,72969733,72998820,73006620,73007297,73043398,73089711,73129486,73211698,73250034,73256023,73282503,73305641,73311923,73320175,73320400,73321574,73372841,73373929,73385778,73390283,73420855,73428877,73463911,73484484,73507101,73511193,73541200,73555337,73571264,73619895,73638782,73654929,73679741,73699507,73716258,73777134,73814678,73839249,73897666,73906143,73961750,73977683,73978594,73982121,73989658,74003558,74014431,74030038,74067710,74069109,74120376,74139785,74211446,74222008,74277178,74294891,74308096,74386317,74411438,74412115,74427276,74433243,74446737,74455214,74522580,74524026,74574217,74608668,74630194,74654852,74725218,74728646,74753060,74756654,74833695,74851637,74852082,74878117,74887320,74888969,74959110,75006691,75009301,75024713,75042426,75067812,75094047,75102846,75178689,75180135,75194272,75202749,75230326,75269027,75272632,75287166,75310961,75339832,75377729,75389450,75412763,75437575,75451475,75453613,75474092,75478184,75508191,75521240,75534968,75545078,75568293,75598529,75621056,75628593,75655500,75706645,75756836,75850381,75860032,75860943,75864470,75872007,75896780,75913281] 4833521
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp4 : scan (rejectedDemand queries 140121294 4833521 table4) upCost 4 75928509 0 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk0 : scan (bucketHit table4) (downCost.drop 31) 4 60518484 0 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk1 : scan (bucketHit table4) (downCost.drop 31) 3 46660383 13858101 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join2 : scan (bucketHit table4) (downCost.drop 30) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 13858101 (downCost.drop 31) 4 60518484 0
    (by decide) (by decide) Down4Chunk0 Down4Chunk1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk3 : scan (bucketHit table4) (downCost.drop 30) 3 46724066 13794418 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join4 : scan (bucketHit table4) (downCost.drop 29) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 13794418 (downCost.drop 30) 4 60518484 0
    (by decide) (by decide) Down4Join2 Down4Chunk3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk5 : scan (bucketHit table4) (downCost.drop 29) 3 46831512 13686972 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join6 : scan (bucketHit table4) (downCost.drop 28) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 13686972 (downCost.drop 29) 4 60518484 0
    (by decide) (by decide) Down4Join4 Down4Chunk5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk7 : scan (bucketHit table4) (downCost.drop 28) 3 46896225 13622259 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join8 : scan (bucketHit table4) (downCost.drop 27) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 13622259 (downCost.drop 28) 4 60518484 0
    (by decide) (by decide) Down4Join6 Down4Chunk7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk9 : scan (bucketHit table4) (downCost.drop 27) 3 46931602 13586882 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join10 : scan (bucketHit table4) (downCost.drop 26) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 13586882 (downCost.drop 27) 4 60518484 0
    (by decide) (by decide) Down4Join8 Down4Chunk9

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk11 : scan (bucketHit table4) (downCost.drop 26) 3 47008805 13509679 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join12 : scan (bucketHit table4) (downCost.drop 25) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 13509679 (downCost.drop 26) 4 60518484 0
    (by decide) (by decide) Down4Join10 Down4Chunk11

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk13 : scan (bucketHit table4) (downCost.drop 25) 3 47050799 13467685 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join14 : scan (bucketHit table4) (downCost.drop 24) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 13467685 (downCost.drop 25) 4 60518484 0
    (by decide) (by decide) Down4Join12 Down4Chunk13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk15 : scan (bucketHit table4) (downCost.drop 24) 3 47142004 13376480 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join16 : scan (bucketHit table4) (downCost.drop 23) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 13376480 (downCost.drop 24) 4 60518484 0
    (by decide) (by decide) Down4Join14 Down4Chunk15

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk17 : scan (bucketHit table4) (downCost.drop 23) 3 47546576 12971908 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join18 : scan (bucketHit table4) (downCost.drop 22) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 12971908 (downCost.drop 23) 4 60518484 0
    (by decide) (by decide) Down4Join16 Down4Chunk17

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk19 : scan (bucketHit table4) (downCost.drop 22) 3 47689723 12828761 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join20 : scan (bucketHit table4) (downCost.drop 21) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 12828761 (downCost.drop 22) 4 60518484 0
    (by decide) (by decide) Down4Join18 Down4Chunk19

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk21 : scan (bucketHit table4) (downCost.drop 21) 3 47930454 12588030 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join22 : scan (bucketHit table4) (downCost.drop 20) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 12588030 (downCost.drop 21) 4 60518484 0
    (by decide) (by decide) Down4Join20 Down4Chunk21

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk23 : scan (bucketHit table4) (downCost.drop 20) 3 48018061 12500423 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join24 : scan (bucketHit table4) (downCost.drop 19) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 12500423 (downCost.drop 20) 4 60518484 0
    (by decide) (by decide) Down4Join22 Down4Chunk23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk25 : scan (bucketHit table4) (downCost.drop 19) 3 48516325 12002159 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join26 : scan (bucketHit table4) (downCost.drop 18) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 12002159 (downCost.drop 19) 4 60518484 0
    (by decide) (by decide) Down4Join24 Down4Chunk25

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk27 : scan (bucketHit table4) (downCost.drop 18) 3 48628830 11889654 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join28 : scan (bucketHit table4) (downCost.drop 17) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 11889654 (downCost.drop 18) 4 60518484 0
    (by decide) (by decide) Down4Join26 Down4Chunk27

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk29 : scan (bucketHit table4) (downCost.drop 18) 3 48994195 11524289 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk30 : scan (bucketHit table4) (downCost.drop 18) 2 37104541 23413943 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join31 : scan (bucketHit table4) (downCost.drop 17) 3 48994195 11524289 = false := by
  exact scan_reassemble (bucketHit table4) 11889654 (downCost.drop 18) 3 48994195 11524289
    (by decide) (by decide) Down4Chunk29 Down4Chunk30

set_option maxRecDepth 15000 in
private theorem Down4Join32 : scan (bucketHit table4) (downCost.drop 16) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 11524289 (downCost.drop 17) 4 60518484 0
    (by decide) (by decide) Down4Join28 Down4Join31

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk33 : scan (bucketHit table4) (downCost.drop 18) 3 49403939 11114545 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk34 : scan (bucketHit table4) (downCost.drop 18) 2 37514285 23004199 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join35 : scan (bucketHit table4) (downCost.drop 17) 3 49403939 11114545 = false := by
  exact scan_reassemble (bucketHit table4) 11889654 (downCost.drop 18) 3 49403939 11114545
    (by decide) (by decide) Down4Chunk33 Down4Chunk34

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk36 : scan (bucketHit table4) (downCost.drop 17) 2 37879650 22638834 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join37 : scan (bucketHit table4) (downCost.drop 16) 3 49403939 11114545 = false := by
  exact scan_reassemble (bucketHit table4) 11524289 (downCost.drop 17) 3 49403939 11114545
    (by decide) (by decide) Down4Join35 Down4Chunk36

set_option maxRecDepth 15000 in
private theorem Down4Join38 : scan (bucketHit table4) (downCost.drop 15) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 11114545 (downCost.drop 16) 4 60518484 0
    (by decide) (by decide) Down4Join32 Down4Join37

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk39 : scan (bucketHit table4) (downCost.drop 18) 3 49703458 10815026 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk40 : scan (bucketHit table4) (downCost.drop 18) 2 37813804 22704680 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join41 : scan (bucketHit table4) (downCost.drop 17) 3 49703458 10815026 = false := by
  exact scan_reassemble (bucketHit table4) 11889654 (downCost.drop 18) 3 49703458 10815026
    (by decide) (by decide) Down4Chunk39 Down4Chunk40

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk42 : scan (bucketHit table4) (downCost.drop 17) 2 38179169 22339315 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join43 : scan (bucketHit table4) (downCost.drop 16) 3 49703458 10815026 = false := by
  exact scan_reassemble (bucketHit table4) 11524289 (downCost.drop 17) 3 49703458 10815026
    (by decide) (by decide) Down4Join41 Down4Chunk42

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk44 : scan (bucketHit table4) (downCost.drop 16) 2 38588913 21929571 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join45 : scan (bucketHit table4) (downCost.drop 15) 3 49703458 10815026 = false := by
  exact scan_reassemble (bucketHit table4) 11114545 (downCost.drop 16) 3 49703458 10815026
    (by decide) (by decide) Down4Join43 Down4Chunk44

set_option maxRecDepth 15000 in
private theorem Down4Join46 : scan (bucketHit table4) (downCost.drop 14) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 10815026 (downCost.drop 15) 4 60518484 0
    (by decide) (by decide) Down4Join38 Down4Join45

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk47 : scan (bucketHit table4) (downCost.drop 18) 3 50194911 10323573 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk48 : scan (bucketHit table4) (downCost.drop 18) 2 38305257 22213227 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join49 : scan (bucketHit table4) (downCost.drop 17) 3 50194911 10323573 = false := by
  exact scan_reassemble (bucketHit table4) 11889654 (downCost.drop 18) 3 50194911 10323573
    (by decide) (by decide) Down4Chunk47 Down4Chunk48

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk50 : scan (bucketHit table4) (downCost.drop 17) 2 38670622 21847862 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join51 : scan (bucketHit table4) (downCost.drop 16) 3 50194911 10323573 = false := by
  exact scan_reassemble (bucketHit table4) 11524289 (downCost.drop 17) 3 50194911 10323573
    (by decide) (by decide) Down4Join49 Down4Chunk50

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk52 : scan (bucketHit table4) (downCost.drop 16) 2 39080366 21438118 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join53 : scan (bucketHit table4) (downCost.drop 15) 3 50194911 10323573 = false := by
  exact scan_reassemble (bucketHit table4) 11114545 (downCost.drop 16) 3 50194911 10323573
    (by decide) (by decide) Down4Join51 Down4Chunk52

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk54 : scan (bucketHit table4) (downCost.drop 15) 2 39379885 21138599 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join55 : scan (bucketHit table4) (downCost.drop 14) 3 50194911 10323573 = false := by
  exact scan_reassemble (bucketHit table4) 10815026 (downCost.drop 15) 3 50194911 10323573
    (by decide) (by decide) Down4Join53 Down4Chunk54

set_option maxRecDepth 15000 in
private theorem Down4Join56 : scan (bucketHit table4) (downCost.drop 13) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 10323573 (downCost.drop 14) 4 60518484 0
    (by decide) (by decide) Down4Join46 Down4Join55

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk57 : scan (bucketHit table4) (downCost.drop 18) 3 50740247 9778237 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk58 : scan (bucketHit table4) (downCost.drop 18) 2 38850593 21667891 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join59 : scan (bucketHit table4) (downCost.drop 17) 3 50740247 9778237 = false := by
  exact scan_reassemble (bucketHit table4) 11889654 (downCost.drop 18) 3 50740247 9778237
    (by decide) (by decide) Down4Chunk57 Down4Chunk58

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk60 : scan (bucketHit table4) (downCost.drop 17) 2 39215958 21302526 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join61 : scan (bucketHit table4) (downCost.drop 16) 3 50740247 9778237 = false := by
  exact scan_reassemble (bucketHit table4) 11524289 (downCost.drop 17) 3 50740247 9778237
    (by decide) (by decide) Down4Join59 Down4Chunk60

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk62 : scan (bucketHit table4) (downCost.drop 16) 2 39625702 20892782 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join63 : scan (bucketHit table4) (downCost.drop 15) 3 50740247 9778237 = false := by
  exact scan_reassemble (bucketHit table4) 11114545 (downCost.drop 16) 3 50740247 9778237
    (by decide) (by decide) Down4Join61 Down4Chunk62

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk64 : scan (bucketHit table4) (downCost.drop 15) 2 39925221 20593263 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join65 : scan (bucketHit table4) (downCost.drop 14) 3 50740247 9778237 = false := by
  exact scan_reassemble (bucketHit table4) 10815026 (downCost.drop 15) 3 50740247 9778237
    (by decide) (by decide) Down4Join63 Down4Chunk64

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk66 : scan (bucketHit table4) (downCost.drop 14) 2 40416674 20101810 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join67 : scan (bucketHit table4) (downCost.drop 13) 3 50740247 9778237 = false := by
  exact scan_reassemble (bucketHit table4) 10323573 (downCost.drop 14) 3 50740247 9778237
    (by decide) (by decide) Down4Join65 Down4Chunk66

set_option maxRecDepth 15000 in
private theorem Down4Join68 : scan (bucketHit table4) (downCost.drop 12) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 9778237 (downCost.drop 13) 4 60518484 0
    (by decide) (by decide) Down4Join56 Down4Join67

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk69 : scan (bucketHit table4) (downCost.drop 18) 3 50934653 9583831 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk70 : scan (bucketHit table4) (downCost.drop 18) 2 39044999 21473485 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join71 : scan (bucketHit table4) (downCost.drop 17) 3 50934653 9583831 = false := by
  exact scan_reassemble (bucketHit table4) 11889654 (downCost.drop 18) 3 50934653 9583831
    (by decide) (by decide) Down4Chunk69 Down4Chunk70

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk72 : scan (bucketHit table4) (downCost.drop 17) 2 39410364 21108120 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join73 : scan (bucketHit table4) (downCost.drop 16) 3 50934653 9583831 = false := by
  exact scan_reassemble (bucketHit table4) 11524289 (downCost.drop 17) 3 50934653 9583831
    (by decide) (by decide) Down4Join71 Down4Chunk72

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk74 : scan (bucketHit table4) (downCost.drop 16) 2 39820108 20698376 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join75 : scan (bucketHit table4) (downCost.drop 15) 3 50934653 9583831 = false := by
  exact scan_reassemble (bucketHit table4) 11114545 (downCost.drop 16) 3 50934653 9583831
    (by decide) (by decide) Down4Join73 Down4Chunk74

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk76 : scan (bucketHit table4) (downCost.drop 15) 2 40119627 20398857 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join77 : scan (bucketHit table4) (downCost.drop 14) 3 50934653 9583831 = false := by
  exact scan_reassemble (bucketHit table4) 10815026 (downCost.drop 15) 3 50934653 9583831
    (by decide) (by decide) Down4Join75 Down4Chunk76

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk78 : scan (bucketHit table4) (downCost.drop 14) 2 40611080 19907404 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join79 : scan (bucketHit table4) (downCost.drop 13) 3 50934653 9583831 = false := by
  exact scan_reassemble (bucketHit table4) 10323573 (downCost.drop 14) 3 50934653 9583831
    (by decide) (by decide) Down4Join77 Down4Chunk78

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk80 : scan (bucketHit table4) (downCost.drop 13) 2 41156416 19362068 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join81 : scan (bucketHit table4) (downCost.drop 12) 3 50934653 9583831 = false := by
  exact scan_reassemble (bucketHit table4) 9778237 (downCost.drop 13) 3 50934653 9583831
    (by decide) (by decide) Down4Join79 Down4Chunk80

set_option maxRecDepth 15000 in
private theorem Down4Join82 : scan (bucketHit table4) (downCost.drop 11) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 9583831 (downCost.drop 12) 4 60518484 0
    (by decide) (by decide) Down4Join68 Down4Join81

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk83 : scan (bucketHit table4) (downCost.drop 18) 3 52007904 8510580 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk84 : scan (bucketHit table4) (downCost.drop 18) 2 40118250 20400234 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join85 : scan (bucketHit table4) (downCost.drop 17) 3 52007904 8510580 = false := by
  exact scan_reassemble (bucketHit table4) 11889654 (downCost.drop 18) 3 52007904 8510580
    (by decide) (by decide) Down4Chunk83 Down4Chunk84

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk86 : scan (bucketHit table4) (downCost.drop 17) 2 40483615 20034869 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join87 : scan (bucketHit table4) (downCost.drop 16) 3 52007904 8510580 = false := by
  exact scan_reassemble (bucketHit table4) 11524289 (downCost.drop 17) 3 52007904 8510580
    (by decide) (by decide) Down4Join85 Down4Chunk86

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk88 : scan (bucketHit table4) (downCost.drop 16) 2 40893359 19625125 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join89 : scan (bucketHit table4) (downCost.drop 15) 3 52007904 8510580 = false := by
  exact scan_reassemble (bucketHit table4) 11114545 (downCost.drop 16) 3 52007904 8510580
    (by decide) (by decide) Down4Join87 Down4Chunk88

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk90 : scan (bucketHit table4) (downCost.drop 15) 2 41192878 19325606 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join91 : scan (bucketHit table4) (downCost.drop 14) 3 52007904 8510580 = false := by
  exact scan_reassemble (bucketHit table4) 10815026 (downCost.drop 15) 3 52007904 8510580
    (by decide) (by decide) Down4Join89 Down4Chunk90

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk92 : scan (bucketHit table4) (downCost.drop 14) 2 41684331 18834153 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join93 : scan (bucketHit table4) (downCost.drop 13) 3 52007904 8510580 = false := by
  exact scan_reassemble (bucketHit table4) 10323573 (downCost.drop 14) 3 52007904 8510580
    (by decide) (by decide) Down4Join91 Down4Chunk92

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk94 : scan (bucketHit table4) (downCost.drop 13) 2 42229667 18288817 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join95 : scan (bucketHit table4) (downCost.drop 12) 3 52007904 8510580 = false := by
  exact scan_reassemble (bucketHit table4) 9778237 (downCost.drop 13) 3 52007904 8510580
    (by decide) (by decide) Down4Join93 Down4Chunk94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk96 : scan (bucketHit table4) (downCost.drop 12) 2 42424073 18094411 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join97 : scan (bucketHit table4) (downCost.drop 11) 3 52007904 8510580 = false := by
  exact scan_reassemble (bucketHit table4) 9583831 (downCost.drop 12) 3 52007904 8510580
    (by decide) (by decide) Down4Join95 Down4Chunk96

set_option maxRecDepth 15000 in
private theorem Down4Join98 : scan (bucketHit table4) (downCost.drop 10) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 8510580 (downCost.drop 11) 4 60518484 0
    (by decide) (by decide) Down4Join82 Down4Join97

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk99 : scan (bucketHit table4) (downCost.drop 18) 3 52243840 8274644 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk100 : scan (bucketHit table4) (downCost.drop 18) 2 40354186 20164298 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join101 : scan (bucketHit table4) (downCost.drop 17) 3 52243840 8274644 = false := by
  exact scan_reassemble (bucketHit table4) 11889654 (downCost.drop 18) 3 52243840 8274644
    (by decide) (by decide) Down4Chunk99 Down4Chunk100

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk102 : scan (bucketHit table4) (downCost.drop 17) 2 40719551 19798933 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join103 : scan (bucketHit table4) (downCost.drop 16) 3 52243840 8274644 = false := by
  exact scan_reassemble (bucketHit table4) 11524289 (downCost.drop 17) 3 52243840 8274644
    (by decide) (by decide) Down4Join101 Down4Chunk102

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk104 : scan (bucketHit table4) (downCost.drop 16) 2 41129295 19389189 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join105 : scan (bucketHit table4) (downCost.drop 15) 3 52243840 8274644 = false := by
  exact scan_reassemble (bucketHit table4) 11114545 (downCost.drop 16) 3 52243840 8274644
    (by decide) (by decide) Down4Join103 Down4Chunk104

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk106 : scan (bucketHit table4) (downCost.drop 15) 2 41428814 19089670 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join107 : scan (bucketHit table4) (downCost.drop 14) 3 52243840 8274644 = false := by
  exact scan_reassemble (bucketHit table4) 10815026 (downCost.drop 15) 3 52243840 8274644
    (by decide) (by decide) Down4Join105 Down4Chunk106

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk108 : scan (bucketHit table4) (downCost.drop 14) 2 41920267 18598217 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join109 : scan (bucketHit table4) (downCost.drop 13) 3 52243840 8274644 = false := by
  exact scan_reassemble (bucketHit table4) 10323573 (downCost.drop 14) 3 52243840 8274644
    (by decide) (by decide) Down4Join107 Down4Chunk108

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk110 : scan (bucketHit table4) (downCost.drop 13) 2 42465603 18052881 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join111 : scan (bucketHit table4) (downCost.drop 12) 3 52243840 8274644 = false := by
  exact scan_reassemble (bucketHit table4) 9778237 (downCost.drop 13) 3 52243840 8274644
    (by decide) (by decide) Down4Join109 Down4Chunk110

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk112 : scan (bucketHit table4) (downCost.drop 12) 2 42660009 17858475 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join113 : scan (bucketHit table4) (downCost.drop 11) 3 52243840 8274644 = false := by
  exact scan_reassemble (bucketHit table4) 9583831 (downCost.drop 12) 3 52243840 8274644
    (by decide) (by decide) Down4Join111 Down4Chunk112

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk114 : scan (bucketHit table4) (downCost.drop 11) 2 43733260 16785224 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join115 : scan (bucketHit table4) (downCost.drop 10) 3 52243840 8274644 = false := by
  exact scan_reassemble (bucketHit table4) 8510580 (downCost.drop 11) 3 52243840 8274644
    (by decide) (by decide) Down4Join113 Down4Chunk114

set_option maxRecDepth 15000 in
private theorem Down4Join116 : scan (bucketHit table4) (downCost.drop 9) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 8274644 (downCost.drop 10) 4 60518484 0
    (by decide) (by decide) Down4Join98 Down4Join115

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk117 : scan (bucketHit table4) (downCost.drop 18) 3 52738217 7780267 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk118 : scan (bucketHit table4) (downCost.drop 18) 2 40848563 19669921 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join119 : scan (bucketHit table4) (downCost.drop 17) 3 52738217 7780267 = false := by
  exact scan_reassemble (bucketHit table4) 11889654 (downCost.drop 18) 3 52738217 7780267
    (by decide) (by decide) Down4Chunk117 Down4Chunk118

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk120 : scan (bucketHit table4) (downCost.drop 17) 2 41213928 19304556 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join121 : scan (bucketHit table4) (downCost.drop 16) 3 52738217 7780267 = false := by
  exact scan_reassemble (bucketHit table4) 11524289 (downCost.drop 17) 3 52738217 7780267
    (by decide) (by decide) Down4Join119 Down4Chunk120

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk122 : scan (bucketHit table4) (downCost.drop 16) 2 41623672 18894812 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join123 : scan (bucketHit table4) (downCost.drop 15) 3 52738217 7780267 = false := by
  exact scan_reassemble (bucketHit table4) 11114545 (downCost.drop 16) 3 52738217 7780267
    (by decide) (by decide) Down4Join121 Down4Chunk122

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk124 : scan (bucketHit table4) (downCost.drop 15) 2 41923191 18595293 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join125 : scan (bucketHit table4) (downCost.drop 14) 3 52738217 7780267 = false := by
  exact scan_reassemble (bucketHit table4) 10815026 (downCost.drop 15) 3 52738217 7780267
    (by decide) (by decide) Down4Join123 Down4Chunk124

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk126 : scan (bucketHit table4) (downCost.drop 14) 2 42414644 18103840 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join127 : scan (bucketHit table4) (downCost.drop 13) 3 52738217 7780267 = false := by
  exact scan_reassemble (bucketHit table4) 10323573 (downCost.drop 14) 3 52738217 7780267
    (by decide) (by decide) Down4Join125 Down4Chunk126

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk128 : scan (bucketHit table4) (downCost.drop 13) 2 42959980 17558504 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join129 : scan (bucketHit table4) (downCost.drop 12) 3 52738217 7780267 = false := by
  exact scan_reassemble (bucketHit table4) 9778237 (downCost.drop 13) 3 52738217 7780267
    (by decide) (by decide) Down4Join127 Down4Chunk128

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk130 : scan (bucketHit table4) (downCost.drop 12) 2 43154386 17364098 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join131 : scan (bucketHit table4) (downCost.drop 11) 3 52738217 7780267 = false := by
  exact scan_reassemble (bucketHit table4) 9583831 (downCost.drop 12) 3 52738217 7780267
    (by decide) (by decide) Down4Join129 Down4Chunk130

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk132 : scan (bucketHit table4) (downCost.drop 11) 2 44227637 16290847 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join133 : scan (bucketHit table4) (downCost.drop 10) 3 52738217 7780267 = false := by
  exact scan_reassemble (bucketHit table4) 8510580 (downCost.drop 11) 3 52738217 7780267
    (by decide) (by decide) Down4Join131 Down4Chunk132

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk134 : scan (bucketHit table4) (downCost.drop 10) 2 44463573 16054911 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join135 : scan (bucketHit table4) (downCost.drop 9) 3 52738217 7780267 = false := by
  exact scan_reassemble (bucketHit table4) 8274644 (downCost.drop 10) 3 52738217 7780267
    (by decide) (by decide) Down4Join133 Down4Chunk134

set_option maxRecDepth 15000 in
private theorem Down4Join136 : scan (bucketHit table4) (downCost.drop 8) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 7780267 (downCost.drop 9) 4 60518484 0
    (by decide) (by decide) Down4Join116 Down4Join135

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk137 : scan (bucketHit table4) (downCost.drop 18) 3 52996970 7521514 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk138 : scan (bucketHit table4) (downCost.drop 18) 2 41107316 19411168 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join139 : scan (bucketHit table4) (downCost.drop 17) 3 52996970 7521514 = false := by
  exact scan_reassemble (bucketHit table4) 11889654 (downCost.drop 18) 3 52996970 7521514
    (by decide) (by decide) Down4Chunk137 Down4Chunk138

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk140 : scan (bucketHit table4) (downCost.drop 17) 2 41472681 19045803 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join141 : scan (bucketHit table4) (downCost.drop 16) 3 52996970 7521514 = false := by
  exact scan_reassemble (bucketHit table4) 11524289 (downCost.drop 17) 3 52996970 7521514
    (by decide) (by decide) Down4Join139 Down4Chunk140

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk142 : scan (bucketHit table4) (downCost.drop 16) 2 41882425 18636059 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join143 : scan (bucketHit table4) (downCost.drop 15) 3 52996970 7521514 = false := by
  exact scan_reassemble (bucketHit table4) 11114545 (downCost.drop 16) 3 52996970 7521514
    (by decide) (by decide) Down4Join141 Down4Chunk142

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk144 : scan (bucketHit table4) (downCost.drop 15) 2 42181944 18336540 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join145 : scan (bucketHit table4) (downCost.drop 14) 3 52996970 7521514 = false := by
  exact scan_reassemble (bucketHit table4) 10815026 (downCost.drop 15) 3 52996970 7521514
    (by decide) (by decide) Down4Join143 Down4Chunk144

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk146 : scan (bucketHit table4) (downCost.drop 14) 2 42673397 17845087 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join147 : scan (bucketHit table4) (downCost.drop 13) 3 52996970 7521514 = false := by
  exact scan_reassemble (bucketHit table4) 10323573 (downCost.drop 14) 3 52996970 7521514
    (by decide) (by decide) Down4Join145 Down4Chunk146

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk148 : scan (bucketHit table4) (downCost.drop 13) 2 43218733 17299751 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join149 : scan (bucketHit table4) (downCost.drop 12) 3 52996970 7521514 = false := by
  exact scan_reassemble (bucketHit table4) 9778237 (downCost.drop 13) 3 52996970 7521514
    (by decide) (by decide) Down4Join147 Down4Chunk148

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk150 : scan (bucketHit table4) (downCost.drop 12) 2 43413139 17105345 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join151 : scan (bucketHit table4) (downCost.drop 11) 3 52996970 7521514 = false := by
  exact scan_reassemble (bucketHit table4) 9583831 (downCost.drop 12) 3 52996970 7521514
    (by decide) (by decide) Down4Join149 Down4Chunk150

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk152 : scan (bucketHit table4) (downCost.drop 11) 2 44486390 16032094 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join153 : scan (bucketHit table4) (downCost.drop 10) 3 52996970 7521514 = false := by
  exact scan_reassemble (bucketHit table4) 8510580 (downCost.drop 11) 3 52996970 7521514
    (by decide) (by decide) Down4Join151 Down4Chunk152

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk154 : scan (bucketHit table4) (downCost.drop 10) 2 44722326 15796158 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join155 : scan (bucketHit table4) (downCost.drop 9) 3 52996970 7521514 = false := by
  exact scan_reassemble (bucketHit table4) 8274644 (downCost.drop 10) 3 52996970 7521514
    (by decide) (by decide) Down4Join153 Down4Chunk154

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk156 : scan (bucketHit table4) (downCost.drop 9) 2 45216703 15301781 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join157 : scan (bucketHit table4) (downCost.drop 8) 3 52996970 7521514 = false := by
  exact scan_reassemble (bucketHit table4) 7780267 (downCost.drop 9) 3 52996970 7521514
    (by decide) (by decide) Down4Join155 Down4Chunk156

set_option maxRecDepth 15000 in
private theorem Down4Join158 : scan (bucketHit table4) (downCost.drop 7) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 7521514 (downCost.drop 8) 4 60518484 0
    (by decide) (by decide) Down4Join136 Down4Join157

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk159 : scan (bucketHit table4) (downCost.drop 18) 3 54721471 5797013 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk160 : scan (bucketHit table4) (downCost.drop 18) 2 42831817 17686667 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join161 : scan (bucketHit table4) (downCost.drop 17) 3 54721471 5797013 = false := by
  exact scan_reassemble (bucketHit table4) 11889654 (downCost.drop 18) 3 54721471 5797013
    (by decide) (by decide) Down4Chunk159 Down4Chunk160

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk162 : scan (bucketHit table4) (downCost.drop 17) 2 43197182 17321302 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join163 : scan (bucketHit table4) (downCost.drop 16) 3 54721471 5797013 = false := by
  exact scan_reassemble (bucketHit table4) 11524289 (downCost.drop 17) 3 54721471 5797013
    (by decide) (by decide) Down4Join161 Down4Chunk162

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk164 : scan (bucketHit table4) (downCost.drop 16) 2 43606926 16911558 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join165 : scan (bucketHit table4) (downCost.drop 15) 3 54721471 5797013 = false := by
  exact scan_reassemble (bucketHit table4) 11114545 (downCost.drop 16) 3 54721471 5797013
    (by decide) (by decide) Down4Join163 Down4Chunk164

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk166 : scan (bucketHit table4) (downCost.drop 15) 2 43906445 16612039 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join167 : scan (bucketHit table4) (downCost.drop 14) 3 54721471 5797013 = false := by
  exact scan_reassemble (bucketHit table4) 10815026 (downCost.drop 15) 3 54721471 5797013
    (by decide) (by decide) Down4Join165 Down4Chunk166

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk168 : scan (bucketHit table4) (downCost.drop 14) 2 44397898 16120586 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join169 : scan (bucketHit table4) (downCost.drop 13) 3 54721471 5797013 = false := by
  exact scan_reassemble (bucketHit table4) 10323573 (downCost.drop 14) 3 54721471 5797013
    (by decide) (by decide) Down4Join167 Down4Chunk168

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk170 : scan (bucketHit table4) (downCost.drop 13) 2 44943234 15575250 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join171 : scan (bucketHit table4) (downCost.drop 12) 3 54721471 5797013 = false := by
  exact scan_reassemble (bucketHit table4) 9778237 (downCost.drop 13) 3 54721471 5797013
    (by decide) (by decide) Down4Join169 Down4Chunk170

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk172 : scan (bucketHit table4) (downCost.drop 12) 2 45137640 15380844 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join173 : scan (bucketHit table4) (downCost.drop 11) 3 54721471 5797013 = false := by
  exact scan_reassemble (bucketHit table4) 9583831 (downCost.drop 12) 3 54721471 5797013
    (by decide) (by decide) Down4Join171 Down4Chunk172

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk174 : scan (bucketHit table4) (downCost.drop 11) 2 46210891 14307593 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join175 : scan (bucketHit table4) (downCost.drop 10) 3 54721471 5797013 = false := by
  exact scan_reassemble (bucketHit table4) 8510580 (downCost.drop 11) 3 54721471 5797013
    (by decide) (by decide) Down4Join173 Down4Chunk174

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk176 : scan (bucketHit table4) (downCost.drop 10) 2 46446827 14071657 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join177 : scan (bucketHit table4) (downCost.drop 9) 3 54721471 5797013 = false := by
  exact scan_reassemble (bucketHit table4) 8274644 (downCost.drop 10) 3 54721471 5797013
    (by decide) (by decide) Down4Join175 Down4Chunk176

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk178 : scan (bucketHit table4) (downCost.drop 9) 2 46941204 13577280 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join179 : scan (bucketHit table4) (downCost.drop 8) 3 54721471 5797013 = false := by
  exact scan_reassemble (bucketHit table4) 7780267 (downCost.drop 9) 3 54721471 5797013
    (by decide) (by decide) Down4Join177 Down4Chunk178

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk180 : scan (bucketHit table4) (downCost.drop 8) 2 47199957 13318527 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join181 : scan (bucketHit table4) (downCost.drop 7) 3 54721471 5797013 = false := by
  exact scan_reassemble (bucketHit table4) 7521514 (downCost.drop 8) 3 54721471 5797013
    (by decide) (by decide) Down4Join179 Down4Chunk180

set_option maxRecDepth 15000 in
private theorem Down4Join182 : scan (bucketHit table4) (downCost.drop 6) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 5797013 (downCost.drop 7) 4 60518484 0
    (by decide) (by decide) Down4Join158 Down4Join181

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk183 : scan (bucketHit table4) (downCost.drop 18) 3 56766696 3751788 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk184 : scan (bucketHit table4) (downCost.drop 18) 2 44877042 15641442 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join185 : scan (bucketHit table4) (downCost.drop 17) 3 56766696 3751788 = false := by
  exact scan_reassemble (bucketHit table4) 11889654 (downCost.drop 18) 3 56766696 3751788
    (by decide) (by decide) Down4Chunk183 Down4Chunk184

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk186 : scan (bucketHit table4) (downCost.drop 17) 2 45242407 15276077 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join187 : scan (bucketHit table4) (downCost.drop 16) 3 56766696 3751788 = false := by
  exact scan_reassemble (bucketHit table4) 11524289 (downCost.drop 17) 3 56766696 3751788
    (by decide) (by decide) Down4Join185 Down4Chunk186

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk188 : scan (bucketHit table4) (downCost.drop 16) 2 45652151 14866333 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join189 : scan (bucketHit table4) (downCost.drop 15) 3 56766696 3751788 = false := by
  exact scan_reassemble (bucketHit table4) 11114545 (downCost.drop 16) 3 56766696 3751788
    (by decide) (by decide) Down4Join187 Down4Chunk188

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk190 : scan (bucketHit table4) (downCost.drop 15) 2 45951670 14566814 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join191 : scan (bucketHit table4) (downCost.drop 14) 3 56766696 3751788 = false := by
  exact scan_reassemble (bucketHit table4) 10815026 (downCost.drop 15) 3 56766696 3751788
    (by decide) (by decide) Down4Join189 Down4Chunk190

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk192 : scan (bucketHit table4) (downCost.drop 14) 2 46443123 14075361 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join193 : scan (bucketHit table4) (downCost.drop 13) 3 56766696 3751788 = false := by
  exact scan_reassemble (bucketHit table4) 10323573 (downCost.drop 14) 3 56766696 3751788
    (by decide) (by decide) Down4Join191 Down4Chunk192

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk194 : scan (bucketHit table4) (downCost.drop 13) 2 46988459 13530025 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join195 : scan (bucketHit table4) (downCost.drop 12) 3 56766696 3751788 = false := by
  exact scan_reassemble (bucketHit table4) 9778237 (downCost.drop 13) 3 56766696 3751788
    (by decide) (by decide) Down4Join193 Down4Chunk194

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk196 : scan (bucketHit table4) (downCost.drop 12) 2 47182865 13335619 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join197 : scan (bucketHit table4) (downCost.drop 11) 3 56766696 3751788 = false := by
  exact scan_reassemble (bucketHit table4) 9583831 (downCost.drop 12) 3 56766696 3751788
    (by decide) (by decide) Down4Join195 Down4Chunk196

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk198 : scan (bucketHit table4) (downCost.drop 11) 2 48256116 12262368 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join199 : scan (bucketHit table4) (downCost.drop 10) 3 56766696 3751788 = false := by
  exact scan_reassemble (bucketHit table4) 8510580 (downCost.drop 11) 3 56766696 3751788
    (by decide) (by decide) Down4Join197 Down4Chunk198

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk200 : scan (bucketHit table4) (downCost.drop 10) 2 48492052 12026432 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join201 : scan (bucketHit table4) (downCost.drop 9) 3 56766696 3751788 = false := by
  exact scan_reassemble (bucketHit table4) 8274644 (downCost.drop 10) 3 56766696 3751788
    (by decide) (by decide) Down4Join199 Down4Chunk200

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk202 : scan (bucketHit table4) (downCost.drop 9) 2 48986429 11532055 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join203 : scan (bucketHit table4) (downCost.drop 8) 3 56766696 3751788 = false := by
  exact scan_reassemble (bucketHit table4) 7780267 (downCost.drop 9) 3 56766696 3751788
    (by decide) (by decide) Down4Join201 Down4Chunk202

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk204 : scan (bucketHit table4) (downCost.drop 8) 2 49245182 11273302 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join205 : scan (bucketHit table4) (downCost.drop 7) 3 56766696 3751788 = false := by
  exact scan_reassemble (bucketHit table4) 7521514 (downCost.drop 8) 3 56766696 3751788
    (by decide) (by decide) Down4Join203 Down4Chunk204

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk206 : scan (bucketHit table4) (downCost.drop 7) 2 50969683 9548801 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join207 : scan (bucketHit table4) (downCost.drop 6) 3 56766696 3751788 = false := by
  exact scan_reassemble (bucketHit table4) 5797013 (downCost.drop 7) 3 56766696 3751788
    (by decide) (by decide) Down4Join205 Down4Chunk206

set_option maxRecDepth 15000 in
private theorem Down4Join208 : scan (bucketHit table4) (downCost.drop 5) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 3751788 (downCost.drop 6) 4 60518484 0
    (by decide) (by decide) Down4Join182 Down4Join207

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk209 : scan (bucketHit table4) (downCost.drop 18) 3 57526131 2992353 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk210 : scan (bucketHit table4) (downCost.drop 18) 2 45636477 14882007 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join211 : scan (bucketHit table4) (downCost.drop 17) 3 57526131 2992353 = false := by
  exact scan_reassemble (bucketHit table4) 11889654 (downCost.drop 18) 3 57526131 2992353
    (by decide) (by decide) Down4Chunk209 Down4Chunk210

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk212 : scan (bucketHit table4) (downCost.drop 17) 2 46001842 14516642 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join213 : scan (bucketHit table4) (downCost.drop 16) 3 57526131 2992353 = false := by
  exact scan_reassemble (bucketHit table4) 11524289 (downCost.drop 17) 3 57526131 2992353
    (by decide) (by decide) Down4Join211 Down4Chunk212

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk214 : scan (bucketHit table4) (downCost.drop 16) 2 46411586 14106898 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join215 : scan (bucketHit table4) (downCost.drop 15) 3 57526131 2992353 = false := by
  exact scan_reassemble (bucketHit table4) 11114545 (downCost.drop 16) 3 57526131 2992353
    (by decide) (by decide) Down4Join213 Down4Chunk214

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk216 : scan (bucketHit table4) (downCost.drop 15) 2 46711105 13807379 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join217 : scan (bucketHit table4) (downCost.drop 14) 3 57526131 2992353 = false := by
  exact scan_reassemble (bucketHit table4) 10815026 (downCost.drop 15) 3 57526131 2992353
    (by decide) (by decide) Down4Join215 Down4Chunk216

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk218 : scan (bucketHit table4) (downCost.drop 14) 2 47202558 13315926 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join219 : scan (bucketHit table4) (downCost.drop 13) 3 57526131 2992353 = false := by
  exact scan_reassemble (bucketHit table4) 10323573 (downCost.drop 14) 3 57526131 2992353
    (by decide) (by decide) Down4Join217 Down4Chunk218

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk220 : scan (bucketHit table4) (downCost.drop 13) 2 47747894 12770590 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join221 : scan (bucketHit table4) (downCost.drop 12) 3 57526131 2992353 = false := by
  exact scan_reassemble (bucketHit table4) 9778237 (downCost.drop 13) 3 57526131 2992353
    (by decide) (by decide) Down4Join219 Down4Chunk220

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk222 : scan (bucketHit table4) (downCost.drop 12) 2 47942300 12576184 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join223 : scan (bucketHit table4) (downCost.drop 11) 3 57526131 2992353 = false := by
  exact scan_reassemble (bucketHit table4) 9583831 (downCost.drop 12) 3 57526131 2992353
    (by decide) (by decide) Down4Join221 Down4Chunk222

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk224 : scan (bucketHit table4) (downCost.drop 11) 2 49015551 11502933 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join225 : scan (bucketHit table4) (downCost.drop 10) 3 57526131 2992353 = false := by
  exact scan_reassemble (bucketHit table4) 8510580 (downCost.drop 11) 3 57526131 2992353
    (by decide) (by decide) Down4Join223 Down4Chunk224

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk226 : scan (bucketHit table4) (downCost.drop 10) 2 49251487 11266997 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join227 : scan (bucketHit table4) (downCost.drop 9) 3 57526131 2992353 = false := by
  exact scan_reassemble (bucketHit table4) 8274644 (downCost.drop 10) 3 57526131 2992353
    (by decide) (by decide) Down4Join225 Down4Chunk226

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk228 : scan (bucketHit table4) (downCost.drop 9) 2 49745864 10772620 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join229 : scan (bucketHit table4) (downCost.drop 8) 3 57526131 2992353 = false := by
  exact scan_reassemble (bucketHit table4) 7780267 (downCost.drop 9) 3 57526131 2992353
    (by decide) (by decide) Down4Join227 Down4Chunk228

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk230 : scan (bucketHit table4) (downCost.drop 8) 2 50004617 10513867 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join231 : scan (bucketHit table4) (downCost.drop 7) 3 57526131 2992353 = false := by
  exact scan_reassemble (bucketHit table4) 7521514 (downCost.drop 8) 3 57526131 2992353
    (by decide) (by decide) Down4Join229 Down4Chunk230

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk232 : scan (bucketHit table4) (downCost.drop 7) 2 51729118 8789366 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join233 : scan (bucketHit table4) (downCost.drop 6) 3 57526131 2992353 = false := by
  exact scan_reassemble (bucketHit table4) 5797013 (downCost.drop 7) 3 57526131 2992353
    (by decide) (by decide) Down4Join231 Down4Chunk232

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk234 : scan (bucketHit table4) (downCost.drop 6) 2 53774343 6744141 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join235 : scan (bucketHit table4) (downCost.drop 5) 3 57526131 2992353 = false := by
  exact scan_reassemble (bucketHit table4) 3751788 (downCost.drop 6) 3 57526131 2992353
    (by decide) (by decide) Down4Join233 Down4Chunk234

set_option maxRecDepth 15000 in
private theorem Down4Join236 : scan (bucketHit table4) (downCost.drop 4) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 2992353 (downCost.drop 5) 4 60518484 0
    (by decide) (by decide) Down4Join208 Down4Join235

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk237 : scan (bucketHit table4) (downCost.drop 18) 3 57921217 2597267 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk238 : scan (bucketHit table4) (downCost.drop 18) 2 46031563 14486921 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join239 : scan (bucketHit table4) (downCost.drop 17) 3 57921217 2597267 = false := by
  exact scan_reassemble (bucketHit table4) 11889654 (downCost.drop 18) 3 57921217 2597267
    (by decide) (by decide) Down4Chunk237 Down4Chunk238

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk240 : scan (bucketHit table4) (downCost.drop 17) 2 46396928 14121556 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join241 : scan (bucketHit table4) (downCost.drop 16) 3 57921217 2597267 = false := by
  exact scan_reassemble (bucketHit table4) 11524289 (downCost.drop 17) 3 57921217 2597267
    (by decide) (by decide) Down4Join239 Down4Chunk240

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk242 : scan (bucketHit table4) (downCost.drop 16) 2 46806672 13711812 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join243 : scan (bucketHit table4) (downCost.drop 15) 3 57921217 2597267 = false := by
  exact scan_reassemble (bucketHit table4) 11114545 (downCost.drop 16) 3 57921217 2597267
    (by decide) (by decide) Down4Join241 Down4Chunk242

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk244 : scan (bucketHit table4) (downCost.drop 15) 2 47106191 13412293 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join245 : scan (bucketHit table4) (downCost.drop 14) 3 57921217 2597267 = false := by
  exact scan_reassemble (bucketHit table4) 10815026 (downCost.drop 15) 3 57921217 2597267
    (by decide) (by decide) Down4Join243 Down4Chunk244

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk246 : scan (bucketHit table4) (downCost.drop 14) 2 47597644 12920840 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join247 : scan (bucketHit table4) (downCost.drop 13) 3 57921217 2597267 = false := by
  exact scan_reassemble (bucketHit table4) 10323573 (downCost.drop 14) 3 57921217 2597267
    (by decide) (by decide) Down4Join245 Down4Chunk246

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk248 : scan (bucketHit table4) (downCost.drop 13) 2 48142980 12375504 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join249 : scan (bucketHit table4) (downCost.drop 12) 3 57921217 2597267 = false := by
  exact scan_reassemble (bucketHit table4) 9778237 (downCost.drop 13) 3 57921217 2597267
    (by decide) (by decide) Down4Join247 Down4Chunk248

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk250 : scan (bucketHit table4) (downCost.drop 12) 2 48337386 12181098 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join251 : scan (bucketHit table4) (downCost.drop 11) 3 57921217 2597267 = false := by
  exact scan_reassemble (bucketHit table4) 9583831 (downCost.drop 12) 3 57921217 2597267
    (by decide) (by decide) Down4Join249 Down4Chunk250

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk252 : scan (bucketHit table4) (downCost.drop 11) 2 49410637 11107847 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join253 : scan (bucketHit table4) (downCost.drop 10) 3 57921217 2597267 = false := by
  exact scan_reassemble (bucketHit table4) 8510580 (downCost.drop 11) 3 57921217 2597267
    (by decide) (by decide) Down4Join251 Down4Chunk252

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk254 : scan (bucketHit table4) (downCost.drop 10) 2 49646573 10871911 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join255 : scan (bucketHit table4) (downCost.drop 9) 3 57921217 2597267 = false := by
  exact scan_reassemble (bucketHit table4) 8274644 (downCost.drop 10) 3 57921217 2597267
    (by decide) (by decide) Down4Join253 Down4Chunk254

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk256 : scan (bucketHit table4) (downCost.drop 9) 2 50140950 10377534 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join257 : scan (bucketHit table4) (downCost.drop 8) 3 57921217 2597267 = false := by
  exact scan_reassemble (bucketHit table4) 7780267 (downCost.drop 9) 3 57921217 2597267
    (by decide) (by decide) Down4Join255 Down4Chunk256

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk258 : scan (bucketHit table4) (downCost.drop 8) 2 50399703 10118781 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join259 : scan (bucketHit table4) (downCost.drop 7) 3 57921217 2597267 = false := by
  exact scan_reassemble (bucketHit table4) 7521514 (downCost.drop 8) 3 57921217 2597267
    (by decide) (by decide) Down4Join257 Down4Chunk258

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk260 : scan (bucketHit table4) (downCost.drop 7) 2 52124204 8394280 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join261 : scan (bucketHit table4) (downCost.drop 6) 3 57921217 2597267 = false := by
  exact scan_reassemble (bucketHit table4) 5797013 (downCost.drop 7) 3 57921217 2597267
    (by decide) (by decide) Down4Join259 Down4Chunk260

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk262 : scan (bucketHit table4) (downCost.drop 6) 2 54169429 6349055 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join263 : scan (bucketHit table4) (downCost.drop 5) 3 57921217 2597267 = false := by
  exact scan_reassemble (bucketHit table4) 3751788 (downCost.drop 6) 3 57921217 2597267
    (by decide) (by decide) Down4Join261 Down4Chunk262

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk264 : scan (bucketHit table4) (downCost.drop 5) 2 54928864 5589620 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join265 : scan (bucketHit table4) (downCost.drop 4) 3 57921217 2597267 = false := by
  exact scan_reassemble (bucketHit table4) 2992353 (downCost.drop 5) 3 57921217 2597267
    (by decide) (by decide) Down4Join263 Down4Chunk264

set_option maxRecDepth 15000 in
private theorem Down4Join266 : scan (bucketHit table4) (downCost.drop 3) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 2597267 (downCost.drop 4) 4 60518484 0
    (by decide) (by decide) Down4Join236 Down4Join265

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk267 : scan (bucketHit table4) (downCost.drop 18) 3 58743038 1775446 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk268 : scan (bucketHit table4) (downCost.drop 18) 2 46853384 13665100 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join269 : scan (bucketHit table4) (downCost.drop 17) 3 58743038 1775446 = false := by
  exact scan_reassemble (bucketHit table4) 11889654 (downCost.drop 18) 3 58743038 1775446
    (by decide) (by decide) Down4Chunk267 Down4Chunk268

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk270 : scan (bucketHit table4) (downCost.drop 17) 2 47218749 13299735 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join271 : scan (bucketHit table4) (downCost.drop 16) 3 58743038 1775446 = false := by
  exact scan_reassemble (bucketHit table4) 11524289 (downCost.drop 17) 3 58743038 1775446
    (by decide) (by decide) Down4Join269 Down4Chunk270

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk272 : scan (bucketHit table4) (downCost.drop 16) 2 47628493 12889991 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join273 : scan (bucketHit table4) (downCost.drop 15) 3 58743038 1775446 = false := by
  exact scan_reassemble (bucketHit table4) 11114545 (downCost.drop 16) 3 58743038 1775446
    (by decide) (by decide) Down4Join271 Down4Chunk272

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk274 : scan (bucketHit table4) (downCost.drop 15) 2 47928012 12590472 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join275 : scan (bucketHit table4) (downCost.drop 14) 3 58743038 1775446 = false := by
  exact scan_reassemble (bucketHit table4) 10815026 (downCost.drop 15) 3 58743038 1775446
    (by decide) (by decide) Down4Join273 Down4Chunk274

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk276 : scan (bucketHit table4) (downCost.drop 14) 2 48419465 12099019 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join277 : scan (bucketHit table4) (downCost.drop 13) 3 58743038 1775446 = false := by
  exact scan_reassemble (bucketHit table4) 10323573 (downCost.drop 14) 3 58743038 1775446
    (by decide) (by decide) Down4Join275 Down4Chunk276

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk278 : scan (bucketHit table4) (downCost.drop 13) 2 48964801 11553683 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join279 : scan (bucketHit table4) (downCost.drop 12) 3 58743038 1775446 = false := by
  exact scan_reassemble (bucketHit table4) 9778237 (downCost.drop 13) 3 58743038 1775446
    (by decide) (by decide) Down4Join277 Down4Chunk278

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk280 : scan (bucketHit table4) (downCost.drop 12) 2 49159207 11359277 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join281 : scan (bucketHit table4) (downCost.drop 11) 3 58743038 1775446 = false := by
  exact scan_reassemble (bucketHit table4) 9583831 (downCost.drop 12) 3 58743038 1775446
    (by decide) (by decide) Down4Join279 Down4Chunk280

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk282 : scan (bucketHit table4) (downCost.drop 11) 2 50232458 10286026 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join283 : scan (bucketHit table4) (downCost.drop 10) 3 58743038 1775446 = false := by
  exact scan_reassemble (bucketHit table4) 8510580 (downCost.drop 11) 3 58743038 1775446
    (by decide) (by decide) Down4Join281 Down4Chunk282

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk284 : scan (bucketHit table4) (downCost.drop 10) 2 50468394 10050090 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join285 : scan (bucketHit table4) (downCost.drop 9) 3 58743038 1775446 = false := by
  exact scan_reassemble (bucketHit table4) 8274644 (downCost.drop 10) 3 58743038 1775446
    (by decide) (by decide) Down4Join283 Down4Chunk284

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk286 : scan (bucketHit table4) (downCost.drop 9) 2 50962771 9555713 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join287 : scan (bucketHit table4) (downCost.drop 8) 3 58743038 1775446 = false := by
  exact scan_reassemble (bucketHit table4) 7780267 (downCost.drop 9) 3 58743038 1775446
    (by decide) (by decide) Down4Join285 Down4Chunk286

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk288 : scan (bucketHit table4) (downCost.drop 8) 2 51221524 9296960 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join289 : scan (bucketHit table4) (downCost.drop 7) 3 58743038 1775446 = false := by
  exact scan_reassemble (bucketHit table4) 7521514 (downCost.drop 8) 3 58743038 1775446
    (by decide) (by decide) Down4Join287 Down4Chunk288

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk290 : scan (bucketHit table4) (downCost.drop 7) 2 52946025 7572459 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join291 : scan (bucketHit table4) (downCost.drop 6) 3 58743038 1775446 = false := by
  exact scan_reassemble (bucketHit table4) 5797013 (downCost.drop 7) 3 58743038 1775446
    (by decide) (by decide) Down4Join289 Down4Chunk290

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk292 : scan (bucketHit table4) (downCost.drop 6) 2 54991250 5527234 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join293 : scan (bucketHit table4) (downCost.drop 5) 3 58743038 1775446 = false := by
  exact scan_reassemble (bucketHit table4) 3751788 (downCost.drop 6) 3 58743038 1775446
    (by decide) (by decide) Down4Join291 Down4Chunk292

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk294 : scan (bucketHit table4) (downCost.drop 5) 2 55750685 4767799 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join295 : scan (bucketHit table4) (downCost.drop 4) 3 58743038 1775446 = false := by
  exact scan_reassemble (bucketHit table4) 2992353 (downCost.drop 5) 3 58743038 1775446
    (by decide) (by decide) Down4Join293 Down4Chunk294

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk296 : scan (bucketHit table4) (downCost.drop 4) 2 56145771 4372713 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join297 : scan (bucketHit table4) (downCost.drop 3) 3 58743038 1775446 = false := by
  exact scan_reassemble (bucketHit table4) 2597267 (downCost.drop 4) 3 58743038 1775446
    (by decide) (by decide) Down4Join295 Down4Chunk296

set_option maxRecDepth 15000 in
private theorem Down4Join298 : scan (bucketHit table4) (downCost.drop 2) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 1775446 (downCost.drop 3) 4 60518484 0
    (by decide) (by decide) Down4Join266 Down4Join297

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk299 : scan (bucketHit table4) (downCost.drop 18) 3 60057676 460808 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk300 : scan (bucketHit table4) (downCost.drop 18) 2 48168022 12350462 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join301 : scan (bucketHit table4) (downCost.drop 17) 3 60057676 460808 = false := by
  exact scan_reassemble (bucketHit table4) 11889654 (downCost.drop 18) 3 60057676 460808
    (by decide) (by decide) Down4Chunk299 Down4Chunk300

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk302 : scan (bucketHit table4) (downCost.drop 17) 2 48533387 11985097 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join303 : scan (bucketHit table4) (downCost.drop 16) 3 60057676 460808 = false := by
  exact scan_reassemble (bucketHit table4) 11524289 (downCost.drop 17) 3 60057676 460808
    (by decide) (by decide) Down4Join301 Down4Chunk302

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk304 : scan (bucketHit table4) (downCost.drop 16) 2 48943131 11575353 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join305 : scan (bucketHit table4) (downCost.drop 15) 3 60057676 460808 = false := by
  exact scan_reassemble (bucketHit table4) 11114545 (downCost.drop 16) 3 60057676 460808
    (by decide) (by decide) Down4Join303 Down4Chunk304

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk306 : scan (bucketHit table4) (downCost.drop 15) 2 49242650 11275834 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join307 : scan (bucketHit table4) (downCost.drop 14) 3 60057676 460808 = false := by
  exact scan_reassemble (bucketHit table4) 10815026 (downCost.drop 15) 3 60057676 460808
    (by decide) (by decide) Down4Join305 Down4Chunk306

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk308 : scan (bucketHit table4) (downCost.drop 14) 2 49734103 10784381 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join309 : scan (bucketHit table4) (downCost.drop 13) 3 60057676 460808 = false := by
  exact scan_reassemble (bucketHit table4) 10323573 (downCost.drop 14) 3 60057676 460808
    (by decide) (by decide) Down4Join307 Down4Chunk308

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk310 : scan (bucketHit table4) (downCost.drop 13) 2 50279439 10239045 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join311 : scan (bucketHit table4) (downCost.drop 12) 3 60057676 460808 = false := by
  exact scan_reassemble (bucketHit table4) 9778237 (downCost.drop 13) 3 60057676 460808
    (by decide) (by decide) Down4Join309 Down4Chunk310

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk312 : scan (bucketHit table4) (downCost.drop 12) 2 50473845 10044639 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join313 : scan (bucketHit table4) (downCost.drop 11) 3 60057676 460808 = false := by
  exact scan_reassemble (bucketHit table4) 9583831 (downCost.drop 12) 3 60057676 460808
    (by decide) (by decide) Down4Join311 Down4Chunk312

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk314 : scan (bucketHit table4) (downCost.drop 11) 2 51547096 8971388 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join315 : scan (bucketHit table4) (downCost.drop 10) 3 60057676 460808 = false := by
  exact scan_reassemble (bucketHit table4) 8510580 (downCost.drop 11) 3 60057676 460808
    (by decide) (by decide) Down4Join313 Down4Chunk314

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk316 : scan (bucketHit table4) (downCost.drop 10) 2 51783032 8735452 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join317 : scan (bucketHit table4) (downCost.drop 9) 3 60057676 460808 = false := by
  exact scan_reassemble (bucketHit table4) 8274644 (downCost.drop 10) 3 60057676 460808
    (by decide) (by decide) Down4Join315 Down4Chunk316

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk318 : scan (bucketHit table4) (downCost.drop 9) 2 52277409 8241075 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join319 : scan (bucketHit table4) (downCost.drop 8) 3 60057676 460808 = false := by
  exact scan_reassemble (bucketHit table4) 7780267 (downCost.drop 9) 3 60057676 460808
    (by decide) (by decide) Down4Join317 Down4Chunk318

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk320 : scan (bucketHit table4) (downCost.drop 8) 2 52536162 7982322 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join321 : scan (bucketHit table4) (downCost.drop 7) 3 60057676 460808 = false := by
  exact scan_reassemble (bucketHit table4) 7521514 (downCost.drop 8) 3 60057676 460808
    (by decide) (by decide) Down4Join319 Down4Chunk320

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk322 : scan (bucketHit table4) (downCost.drop 7) 2 54260663 6257821 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join323 : scan (bucketHit table4) (downCost.drop 6) 3 60057676 460808 = false := by
  exact scan_reassemble (bucketHit table4) 5797013 (downCost.drop 7) 3 60057676 460808
    (by decide) (by decide) Down4Join321 Down4Chunk322

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk324 : scan (bucketHit table4) (downCost.drop 6) 2 56305888 4212596 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join325 : scan (bucketHit table4) (downCost.drop 5) 3 60057676 460808 = false := by
  exact scan_reassemble (bucketHit table4) 3751788 (downCost.drop 6) 3 60057676 460808
    (by decide) (by decide) Down4Join323 Down4Chunk324

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk326 : scan (bucketHit table4) (downCost.drop 5) 2 57065323 3453161 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join327 : scan (bucketHit table4) (downCost.drop 4) 3 60057676 460808 = false := by
  exact scan_reassemble (bucketHit table4) 2992353 (downCost.drop 5) 3 60057676 460808
    (by decide) (by decide) Down4Join325 Down4Chunk326

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk328 : scan (bucketHit table4) (downCost.drop 4) 2 57460409 3058075 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join329 : scan (bucketHit table4) (downCost.drop 3) 3 60057676 460808 = false := by
  exact scan_reassemble (bucketHit table4) 2597267 (downCost.drop 4) 3 60057676 460808
    (by decide) (by decide) Down4Join327 Down4Chunk328

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk330 : scan (bucketHit table4) (downCost.drop 3) 2 58282230 2236254 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join331 : scan (bucketHit table4) (downCost.drop 2) 3 60057676 460808 = false := by
  exact scan_reassemble (bucketHit table4) 1775446 (downCost.drop 3) 3 60057676 460808
    (by decide) (by decide) Down4Join329 Down4Chunk330

set_option maxRecDepth 15000 in
private theorem Down4Join332 : scan (bucketHit table4) (downCost.drop 1) 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 460808 (downCost.drop 2) 4 60518484 0
    (by decide) (by decide) Down4Join298 Down4Join331

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk333 : scan (bucketHit table4) (downCost.drop 18) 3 60518484 0 = false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk334 : scan (bucketHit table4) (downCost.drop 18) 2 48628830 11889654 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join335 : scan (bucketHit table4) (downCost.drop 17) 3 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 11889654 (downCost.drop 18) 3 60518484 0
    (by decide) (by decide) Down4Chunk333 Down4Chunk334

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk336 : scan (bucketHit table4) (downCost.drop 17) 2 48994195 11524289 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join337 : scan (bucketHit table4) (downCost.drop 16) 3 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 11524289 (downCost.drop 17) 3 60518484 0
    (by decide) (by decide) Down4Join335 Down4Chunk336

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk338 : scan (bucketHit table4) (downCost.drop 16) 2 49403939 11114545 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join339 : scan (bucketHit table4) (downCost.drop 15) 3 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 11114545 (downCost.drop 16) 3 60518484 0
    (by decide) (by decide) Down4Join337 Down4Chunk338

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk340 : scan (bucketHit table4) (downCost.drop 15) 2 49703458 10815026 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join341 : scan (bucketHit table4) (downCost.drop 14) 3 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 10815026 (downCost.drop 15) 3 60518484 0
    (by decide) (by decide) Down4Join339 Down4Chunk340

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk342 : scan (bucketHit table4) (downCost.drop 14) 2 50194911 10323573 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join343 : scan (bucketHit table4) (downCost.drop 13) 3 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 10323573 (downCost.drop 14) 3 60518484 0
    (by decide) (by decide) Down4Join341 Down4Chunk342

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk344 : scan (bucketHit table4) (downCost.drop 13) 2 50740247 9778237 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join345 : scan (bucketHit table4) (downCost.drop 12) 3 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 9778237 (downCost.drop 13) 3 60518484 0
    (by decide) (by decide) Down4Join343 Down4Chunk344

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk346 : scan (bucketHit table4) (downCost.drop 12) 2 50934653 9583831 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join347 : scan (bucketHit table4) (downCost.drop 11) 3 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 9583831 (downCost.drop 12) 3 60518484 0
    (by decide) (by decide) Down4Join345 Down4Chunk346

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk348 : scan (bucketHit table4) (downCost.drop 11) 2 52007904 8510580 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join349 : scan (bucketHit table4) (downCost.drop 10) 3 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 8510580 (downCost.drop 11) 3 60518484 0
    (by decide) (by decide) Down4Join347 Down4Chunk348

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk350 : scan (bucketHit table4) (downCost.drop 10) 2 52243840 8274644 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join351 : scan (bucketHit table4) (downCost.drop 9) 3 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 8274644 (downCost.drop 10) 3 60518484 0
    (by decide) (by decide) Down4Join349 Down4Chunk350

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk352 : scan (bucketHit table4) (downCost.drop 9) 2 52738217 7780267 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join353 : scan (bucketHit table4) (downCost.drop 8) 3 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 7780267 (downCost.drop 9) 3 60518484 0
    (by decide) (by decide) Down4Join351 Down4Chunk352

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk354 : scan (bucketHit table4) (downCost.drop 8) 2 52996970 7521514 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join355 : scan (bucketHit table4) (downCost.drop 7) 3 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 7521514 (downCost.drop 8) 3 60518484 0
    (by decide) (by decide) Down4Join353 Down4Chunk354

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk356 : scan (bucketHit table4) (downCost.drop 7) 2 54721471 5797013 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join357 : scan (bucketHit table4) (downCost.drop 6) 3 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 5797013 (downCost.drop 7) 3 60518484 0
    (by decide) (by decide) Down4Join355 Down4Chunk356

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk358 : scan (bucketHit table4) (downCost.drop 6) 2 56766696 3751788 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join359 : scan (bucketHit table4) (downCost.drop 5) 3 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 3751788 (downCost.drop 6) 3 60518484 0
    (by decide) (by decide) Down4Join357 Down4Chunk358

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk360 : scan (bucketHit table4) (downCost.drop 5) 2 57526131 2992353 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join361 : scan (bucketHit table4) (downCost.drop 4) 3 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 2992353 (downCost.drop 5) 3 60518484 0
    (by decide) (by decide) Down4Join359 Down4Chunk360

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk362 : scan (bucketHit table4) (downCost.drop 4) 2 57921217 2597267 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join363 : scan (bucketHit table4) (downCost.drop 3) 3 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 2597267 (downCost.drop 4) 3 60518484 0
    (by decide) (by decide) Down4Join361 Down4Chunk362

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk364 : scan (bucketHit table4) (downCost.drop 3) 2 58743038 1775446 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join365 : scan (bucketHit table4) (downCost.drop 2) 3 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 1775446 (downCost.drop 3) 3 60518484 0
    (by decide) (by decide) Down4Join363 Down4Chunk364

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def Down4Chunk366 : scan (bucketHit table4) (downCost.drop 2) 2 60057676 460808 = false := by decide +kernel

set_option maxRecDepth 15000 in
private theorem Down4Join367 : scan (bucketHit table4) (downCost.drop 1) 3 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 460808 (downCost.drop 2) 3 60518484 0
    (by decide) (by decide) Down4Join365 Down4Chunk366

set_option maxRecDepth 15000 in
private theorem checkDown4 : scan (bucketHit table4) downCost 4 60518484 0 = false := by
  exact scan_reassemble (bucketHit table4) 0 (downCost.drop 1) 4 60518484 0
    (by decide) (by decide) Down4Join332 Down4Join367

set_option maxRecDepth 15000 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140121294+(∑ i ∈ x,i)+(∑ i ∈ y,i)) := by
  apply excludes 140121294 80762030 4 4833521 20243546 downCost upCost queries table4 downOrder upOrder qBound
  · exact floor ([0,460808,1775446,2597267] : List ℕ).toFinset downCost.toFinset 4 2597267 4833521
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299] : List ℕ).toFinset upCost.toFinset 4 7761299 20243546
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp4
  · exact checkDown4
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 15000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro x y hx hy same lower upper q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (same.trans rank) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := SparseExchangePoints.answer
