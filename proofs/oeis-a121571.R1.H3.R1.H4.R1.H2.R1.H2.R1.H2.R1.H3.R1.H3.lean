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

private def table4 : Array (List ℕ) := #[[7447860,9085721,12482490,14313615,18487552],[7157194,16137802,19379343,22776112],[10095476,13492245,35415116,38811885],[9078528,12787038,16580101,19976870,20388584],[15056606,16807290,20204059,34996722],[6865760,6982695,10379464,11946650,14822737,37266290],[9135328,11241443,14638212,18431275,23942897,25686642,29083411],[6851627,10248396,16081525],[8716934,16582676,19979445,35739713],[12730761,17316412,20713181],[6076261,10207793,16884396],[6809483,9167972,10347602,21610113,23360797,26757566],[6791751,8429612,11826381,14085154,23343065],[6501085,10670653,14067422,14256831,15481693,17653600,17794950,19514280,21191719,22911049],[8011218,8519307,25211971,36474482],[12130929,17639467],[9607961,11144050,14540819,16108005,16284564],[14166628,27179823,29847997,30576592,33244766],[8344808,10585334,11012982,11741577,13982103,14409751,23286788,26995298],[6821313,16216462],[15926567,19323336,29030997,35874650],[10195982,12865698,16660303,17039635,20057072],[7846232,9551684,9589977,12986746,14508957,15508173,16228287,27522152,30918921],[27504420],[6239213,9635982,10662440,12413124,15809893,23675635,27072404],[8025107,8237389,13600722,15959211,16997491,17138841,20535610,29373326,33548805],[7863198,13374820,20876393,24273162,35818373],[7264132,8090387,9793526,10660901,13190295,16983358],[7246400,10487941,13884710,15451896,32003210,35399979],[6814384,7269017,22727567,27448143,29191888,32588657],[9115306,10356873,13753642,20377817],[6165204,8759876,28773494,40036005],[17027053,21200990],[],[7190123,11105775,14643894,26866043,30262812],[6563301,7071390,7691274,11088043,26848311],[6507533,19777985,21300196,23019526,24696965,26416295,37710160],[6273664,7581280,7992994,8160044,14660088,28717217,39979728],[12718711,16427221,21144713,22601132],[5990966,9137417,12534186,36164565,39561334],[8033603,8762198,8903548,11430372,12300317],[14881626,17452140,18278395,27583080],[8748065,19721708],[7216603,8103767,13061040,14060256,39379896],[15906545,16370944,19303314,20544881,20956595,24353364],[7685373,9214523,10965207,14361976,18805249],[10724656,12555781,15952550,27925409],[6415281,8796129],[6642470,7242308,12321399,17897014,21293783,21435133,24831902,37054051],[5996887,14003979,16880066,18630750,22027519],[13298772,16695541,21279650],[7667389,13064903,14784233,16461672,18181002,19748188,35508456,38905225],[6229475,7377494,10774263,20481924,27325577,31744435],[12909420,14653165,18049934],[12265122,18221611],[],[8449959,11846728,15126562,18523331],[11486415,18149140,19852279,23249048,31162335,34559104],[10068547,10576636,12327320,15724089,27269300,31144603],[8135651,8140020,10803825,12309588,21153215,25596488,28993257],[6761473,8480803,10158242,11665290,11877572,18165334,21703453,33013509,34716648,38113417],[14178494,25441005],[11828744,13433709,16830478],[12408794,15805563,28818758,31486932],[8477980,8735237,31088326],[8460248,12253311,14458628,17855397],[17357332,17565502,27273163,30669932],[7573600,11107864,14504633,24841173],[7793850,11190619,11228912,14470453,17867222],[31430655],[7878148,8904606,12301375,12959038,25314570],[10147716,24940379,28337148,41350343],[6105364,9502133,9913847,11616986,15013755,18300271,22515328,34060539,37457308],[6332553,7152383,9729322,17595064,19034007,20991833,24784896],[11172635,39804748,43201517],[9930041,11673786,13468160,15070555,20969733,24366502,30830823],[7821871,18619983,22016752],[7002042,7804139,10398811],[15269219,16701223,18665988],[6409659],[6558977,7597257,9347941,9955746,12744710,12886060,16282829,24148571,27545340],[8330993,8710325,9330209,14364839,17120393,31565592],[7178863,8898193,9039543,12436312,12730577,24658461],[6235160,9631929,11199115,22461626,25999745,38221894,41618663],[7164730,10960877,14357646,23195362],[7287320,7629901,16938955,20335724],[16705086,20101855],[9273932,12812051,16520561,25825246,29222015],[6084306,16549603,17963874,21360643,23673900],[6345933,9742702,20862578,21861794],[14613110,18009879,22595530],[7456689,10853458,12090142,15486911,17047415,18766745,20444184,22163514],[7543813,9299637,23492462,26889231,35726947],[8054216,8465930,13200898,16464284,16597667,16891932],[6522754,8281405,19535949,23074068],[5998218,10401656,13798425,15122232,18519001,21805517,25343636,38356831,41753600],[6508621,8051906,11448675,19521816,22539253,22918585],[6973792,15468927,16423168,17990354,21387123],[16973406,29986601,33383370,35127115],[9903080,12118163,16292100],[8703662,10507288,12100431,13904057,23017791],[6552316],[15672476],[9728581,13125350,16391306,19788075,27653817,31050586,32801270],[7577235,8818802,9751198,12215571,12627285,35070838],[6377817,9045991,9774586,12442760,12544789,15941558,16235823,27235423,28954753],[10119738,29504991,31255675,34652444,42518186,45914955],[10669976,15257169,18653938,23683171,27079940],[7395797,8228991,10792566,15072644],[8012341],[6977403,13570224,17108343,29330492,32727261],[9246971,22260166,25656935,27179146],[6270398,6821920,10642225,14038994,15599498,18996267],[6323855,18909402,22306171],[11752981,15016367,15149750],[7412509,13912553,14782498,17450672],[6921126,8953739,11971176,12350508,20760576],[7422277,8389882,10819046,11786651,26579314],[8156013,11552782,16542437,19418524,19939206,22815293,41862077,45258846],[7266794,10804913,15525489,19233999,23027062,26423831,26835545],[7706265,7873315,8000530,8455163,11270084,41443683],[7356232,13312721,21269698],[11278310],[6937838,8466988,9724489,14803580,18200349,27314083],[8479068,14943389,18340158],[6129318,8048594,19177722],[8197912,9236192,11096872,14493641,18943853,20687598,24084367,25787506],[8711656,13115094,13256444,16511863,16794563,28057074,29807758,33204527],[7140359,9222059,10678478,20532115],[6123411,6781074,7690597,20703792,24100561,24241911,27638680],[14966268,18762415,22159184],[18577890],[7799054,8141635,18344021,25731229],[8111824,20613589,33626784,37023553],[7380660,10622201,14791769,18188538,31475438],[12640423,14147471,17544240,19104744,22501513],[],[7392485,13729077,15258227,18654996,19312659,20405680],[7541803,9371129,18287744,20955918,25131397,33969113,37365882],[6708096,8055547,10104865,11217418,12458985,14839833,15855754],[10942429,12686174,16082943,30875606],[6258348,7637153,7825534,12040591,20047683,23444452,23585802,26982571,39995766],[8559270,9690841,14310159,19821781,27323354,30720123],[11960409,13711093,17107862],[8276572],[8145246,8609645,10360329,11542015,13757098,14783556],[6600677,10342597,30819329],[6513812,8191251,9910581,11984314,17495936,19239681,22636450],[9634564,12211503,23474014],[10135715,13532484,29292752],[6242680,9308947,10869451,14266220,17552736,21090855,33313004,36709773],[13518351,14183724],[7022934,10286320,10419703,11986889,27747157,31143926,44157121],[12720625,16896104],[7620461,9034732,19165672,22874182],[6254507,9651276,12437927,18765010,30027521],[11192506,11812390,15209159,15350509,18747278],[6074866,7489137,9661044,10885906,14918493,23899101],[12281160,23401036,26797805],[7535142,7962790,16839827,19508001,20548337],[6548263,8292008,9769501,11688777,13391916,22817905],[9479606,11838095,12876375,22584036,25252210,29427689],[6189236,6417195,10213342,10592674,13610111,19002742,22399511],[6539785,9061212,12862242],[6366825,9763594,11330780,21057459,24343975,27740744,27882094,31278863,43501012],[8905729,9047079,12064516,12443848,23327027,25077711,28474480],[6697329,9512250,10094098,13335639,22926365],[8995167,11781818,19511864,22908633,29371412],[6743334,10536397,19079848],[6709154,7966655,9004935,10105923,10763586,11363424,16442515,25556249,28953018],[16280606,21001182,22744927,26141696],[7306681,13930856],[12735807,22326533,33589044],[6953822,10350591,10538972,14754029,24596101,26299240,29696009,37609296,41006065],[11272708,17023597,18480016,18774281,22171050],[14582612,32043449,35440218],[13208434,16605203,20401350],[13331024],[6041220,8213127,9437989,22270256,33532767],[14697752,18855755,22252524,35265719],[6087225,11785429,14924941,15182198,18423739,29717604,33114373],[6844091,10240860,15786406],[6603540,8434665,11831434,21136119,23804293],[13274747,16897162,17554825,20951594],[7613295,8279182,32932935],[6297713,9459584,9694482,9882863,12856353,14097920,14509634,17906403],[10616599,14325109],[6067700,9464469,21478448,31387340,34784109,47797304],[6547263,12552325,15949094,16360808,18063947,21460716,28962289],[6369420,8788304,10202575,13599344,17631931],[6128869,6518738,7557018,9894690,9915507,13291459],[6851811,10248580,14832689],[7725612,11005446,13301227,14268832,14402215,29061495,32458264],[8152747,14034963,20878616,25297474],[6462459,8206204,8702985,11602973,21716180,23148184,25112949],[10188446,11774650,17032099],[7551113,14044218,15794902,19191671,19333021,22729790,30595532,33992301],[10057378,11760517,14777954,15157286],[7707628,8661869,10229055,13625824],[20822339,24697642],[10530775,17407838,20804607],[8132195,10337512,10680093,11718373,13734281,14076862,15256492,16975822,26566548,28269687,31666456],[7731533,18994044,23152047,26548816],[6986748,7713801,10383517,13160659,16557428],[7069503,8605592,10349337,13746106,20082698,25039971,30120861],[24641365,27309539],[8011667,8474524,8837922,9930943,11408436,21060071,21193454,24456840],[6033539,11118541,20826202,23494376,24222971,26891145],[10594005,13990774,18394212,29939423,33336192],[9862841,11104408,14501177,14912891],[7051519,8005760,9572946,12969715,24983694,25982910,29521029],[6512077,16848617,20245386,21569193,24965962],[6633125,9874666,14498867,17895636,21137177],[6277695,10023984,11853310,13420753,27613578,31010347],[7322401,11148103,12587046,14544872,17322014,18337935,20718783],[7255068,18565124,33357787,36754556],[7021199,8623594,8740529,14522772,17919541,24383862,29464752],[12173022,12999277,15569791],[8609461,20537345],[7077999,8781138,12177907,22838267,26235036,34100778,37497547,39248231],[14024196,15265763,18662532,19074246],[9082858,12824778,16221547,33682384],[7529037,10673432,25118631],[6283616,21704130,25100899],[6265884,13842758,16014665,17239527,19552784,31774933,35171702],[6372283,9769052,16748401],[10491994,13424364,13888763,16665905,20062674],[8483026,12901884,33626107],[6365090,10073600,19378285,22046459,22775054,25443228],[10102642,11516913,12343168,12770816,14913682,25356363,28753132],[6521348,9918117,15414833],[8125029,11521798,16148569,21229459],[13368087,15400700,18418137,18797469],[8426749,12302052,13869238,17266007,29279986,33026275],[8186198,10017323,10444971,14602974,17999743,25865485,29262254],[7030470,10427239,14170958,15874097,19270866],[6386172,6598454,9782941,11533625,14320276,15358556,17717045,18896675,31909870,35306639],[13074855,16092292,16471624],[9021966,11543393,11551360,12644381,14940162],[9004234,10526445,12245775,23539640,26936409,28680154,33761044],[9845139,14926029,21390350,24787119],[8430612,11827381,12114707,12576279],[5998622,12286384,15683153,25390814,27134559,30531328,32234467],[8299544,9225515,11696313,19562055,22958824],[6678389,9346563,12588104],[28623877],[5995799,8321135,9788862,25209376,28606145],[6374361,9771130,11976447,15217988,18614757,23058030,24808714,28205483,36071225,39467994],[17236210,20632979,24790982,32178190],[8625683,20962197,24358966],[10895251,11988272,37922399],[7123263,9791437,10661382,19087384,22883531,25551705,26280300,28948474],[6938738,7080088,10476857,15813205,19209974],[11920170],[12232940,12421321,15818090,24734705,31578358],[8569406,13155057,16551826,17664379,18905946,22302715],[6046438,7465592,8690454,11003711,12723041,37322567]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def checkUp4 : scan (rejectedDemand queries 126065450 5982642 table4) upCost 4 56140141 0 = false := by
  decide +kernel


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk0 :
    scan (bucketHit table4) (downCost.drop 14) 4 47797304 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk1 :
    scan (bucketHit table4) (downCost.drop 14) 3 37443086 10354218 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk2 :
    scan (bucketHit table4) (downCost.drop 13) 4 47797304 0 = false := by
  change scan (bucketHit table4) (10354218 :: downCost.drop 14) 4 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 10354218 (downCost.drop 14) 4 47797304 0
    (by decide) (by decide) checkDown4chunk0 checkDown4chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk3 :
    scan (bucketHit table4) (downCost.drop 15) 3 37934539 9862765 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk4 :
    scan (bucketHit table4) (downCost.drop 15) 2 27280802 20516502 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk5 :
    scan (bucketHit table4) (downCost.drop 14) 3 37934539 9862765 = false := by
  change scan (bucketHit table4) (10653737 :: downCost.drop 15) 3 37934539 9862765 = false
  exact scan_reassemble (bucketHit table4) 10653737 (downCost.drop 15) 3 37934539 9862765
    (by decide) (by decide) checkDown4chunk3 checkDown4chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk6 :
    scan (bucketHit table4) (downCost.drop 14) 2 27580321 20216983 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk7 :
    scan (bucketHit table4) (downCost.drop 13) 3 37934539 9862765 = false := by
  change scan (bucketHit table4) (10354218 :: downCost.drop 14) 3 37934539 9862765 = false
  exact scan_reassemble (bucketHit table4) 10354218 (downCost.drop 14) 3 37934539 9862765
    (by decide) (by decide) checkDown4chunk5 checkDown4chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk8 :
    scan (bucketHit table4) (downCost.drop 12) 4 47797304 0 = false := by
  change scan (bucketHit table4) (9862765 :: downCost.drop 13) 4 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 9862765 (downCost.drop 13) 4 47797304 0
    (by decide) (by decide) checkDown4chunk2 checkDown4chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk9 :
    scan (bucketHit table4) (downCost.drop 17) 3 38479875 9317429 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk10 :
    scan (bucketHit table4) (downCost.drop 17) 2 27051029 20746275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk11 :
    scan (bucketHit table4) (downCost.drop 16) 3 38479875 9317429 = false := by
  change scan (bucketHit table4) (11428846 :: downCost.drop 17) 3 38479875 9317429 = false
  exact scan_reassemble (bucketHit table4) 11428846 (downCost.drop 17) 3 38479875 9317429
    (by decide) (by decide) checkDown4chunk9 checkDown4chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk12 :
    scan (bucketHit table4) (downCost.drop 16) 2 27416394 20380910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk13 :
    scan (bucketHit table4) (downCost.drop 15) 3 38479875 9317429 = false := by
  change scan (bucketHit table4) (11063481 :: downCost.drop 16) 3 38479875 9317429 = false
  exact scan_reassemble (bucketHit table4) 11063481 (downCost.drop 16) 3 38479875 9317429
    (by decide) (by decide) checkDown4chunk11 checkDown4chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk14 :
    scan (bucketHit table4) (downCost.drop 15) 2 27826138 19971166 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk15 :
    scan (bucketHit table4) (downCost.drop 14) 3 38479875 9317429 = false := by
  change scan (bucketHit table4) (10653737 :: downCost.drop 15) 3 38479875 9317429 = false
  exact scan_reassemble (bucketHit table4) 10653737 (downCost.drop 15) 3 38479875 9317429
    (by decide) (by decide) checkDown4chunk13 checkDown4chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk16 :
    scan (bucketHit table4) (downCost.drop 14) 2 28125657 19671647 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk17 :
    scan (bucketHit table4) (downCost.drop 13) 3 38479875 9317429 = false := by
  change scan (bucketHit table4) (10354218 :: downCost.drop 14) 3 38479875 9317429 = false
  exact scan_reassemble (bucketHit table4) 10354218 (downCost.drop 14) 3 38479875 9317429
    (by decide) (by decide) checkDown4chunk15 checkDown4chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk18 :
    scan (bucketHit table4) (downCost.drop 13) 2 28617110 19180194 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk19 :
    scan (bucketHit table4) (downCost.drop 12) 3 38479875 9317429 = false := by
  change scan (bucketHit table4) (9862765 :: downCost.drop 13) 3 38479875 9317429 = false
  exact scan_reassemble (bucketHit table4) 9862765 (downCost.drop 13) 3 38479875 9317429
    (by decide) (by decide) checkDown4chunk17 checkDown4chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk20 :
    scan (bucketHit table4) (downCost.drop 11) 4 47797304 0 = false := by
  change scan (bucketHit table4) (9317429 :: downCost.drop 12) 4 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 9317429 (downCost.drop 12) 4 47797304 0
    (by decide) (by decide) checkDown4chunk8 checkDown4chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk21 :
    scan (bucketHit table4) (downCost.drop 17) 3 38674281 9123023 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk22 :
    scan (bucketHit table4) (downCost.drop 17) 2 27245435 20551869 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk23 :
    scan (bucketHit table4) (downCost.drop 16) 3 38674281 9123023 = false := by
  change scan (bucketHit table4) (11428846 :: downCost.drop 17) 3 38674281 9123023 = false
  exact scan_reassemble (bucketHit table4) 11428846 (downCost.drop 17) 3 38674281 9123023
    (by decide) (by decide) checkDown4chunk21 checkDown4chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk24 :
    scan (bucketHit table4) (downCost.drop 16) 2 27610800 20186504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk25 :
    scan (bucketHit table4) (downCost.drop 15) 3 38674281 9123023 = false := by
  change scan (bucketHit table4) (11063481 :: downCost.drop 16) 3 38674281 9123023 = false
  exact scan_reassemble (bucketHit table4) 11063481 (downCost.drop 16) 3 38674281 9123023
    (by decide) (by decide) checkDown4chunk23 checkDown4chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk26 :
    scan (bucketHit table4) (downCost.drop 15) 2 28020544 19776760 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk27 :
    scan (bucketHit table4) (downCost.drop 14) 3 38674281 9123023 = false := by
  change scan (bucketHit table4) (10653737 :: downCost.drop 15) 3 38674281 9123023 = false
  exact scan_reassemble (bucketHit table4) 10653737 (downCost.drop 15) 3 38674281 9123023
    (by decide) (by decide) checkDown4chunk25 checkDown4chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk28 :
    scan (bucketHit table4) (downCost.drop 14) 2 28320063 19477241 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk29 :
    scan (bucketHit table4) (downCost.drop 13) 3 38674281 9123023 = false := by
  change scan (bucketHit table4) (10354218 :: downCost.drop 14) 3 38674281 9123023 = false
  exact scan_reassemble (bucketHit table4) 10354218 (downCost.drop 14) 3 38674281 9123023
    (by decide) (by decide) checkDown4chunk27 checkDown4chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk30 :
    scan (bucketHit table4) (downCost.drop 13) 2 28811516 18985788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk31 :
    scan (bucketHit table4) (downCost.drop 12) 3 38674281 9123023 = false := by
  change scan (bucketHit table4) (9862765 :: downCost.drop 13) 3 38674281 9123023 = false
  exact scan_reassemble (bucketHit table4) 9862765 (downCost.drop 13) 3 38674281 9123023
    (by decide) (by decide) checkDown4chunk29 checkDown4chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk32 :
    scan (bucketHit table4) (downCost.drop 12) 2 29356852 18440452 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk33 :
    scan (bucketHit table4) (downCost.drop 11) 3 38674281 9123023 = false := by
  change scan (bucketHit table4) (9317429 :: downCost.drop 12) 3 38674281 9123023 = false
  exact scan_reassemble (bucketHit table4) 9317429 (downCost.drop 12) 3 38674281 9123023
    (by decide) (by decide) checkDown4chunk31 checkDown4chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk34 :
    scan (bucketHit table4) (downCost.drop 10) 4 47797304 0 = false := by
  change scan (bucketHit table4) (9123023 :: downCost.drop 11) 4 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 9123023 (downCost.drop 11) 4 47797304 0
    (by decide) (by decide) checkDown4chunk20 checkDown4chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk35 :
    scan (bucketHit table4) (downCost.drop 21) 3 39747532 8049772 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk36 :
    scan (bucketHit table4) (downCost.drop 21) 2 27379579 20417725 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk37 :
    scan (bucketHit table4) (downCost.drop 20) 3 39747532 8049772 = false := by
  change scan (bucketHit table4) (12367953 :: downCost.drop 21) 3 39747532 8049772 = false
  exact scan_reassemble (bucketHit table4) 12367953 (downCost.drop 21) 3 39747532 8049772
    (by decide) (by decide) checkDown4chunk35 checkDown4chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk38 :
    scan (bucketHit table4) (downCost.drop 20) 2 27620310 20176994 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk39 :
    scan (bucketHit table4) (downCost.drop 19) 3 39747532 8049772 = false := by
  change scan (bucketHit table4) (12127222 :: downCost.drop 20) 3 39747532 8049772 = false
  exact scan_reassemble (bucketHit table4) 12127222 (downCost.drop 20) 3 39747532 8049772
    (by decide) (by decide) checkDown4chunk37 checkDown4chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk40 :
    scan (bucketHit table4) (downCost.drop 19) 2 27707917 20089387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk41 :
    scan (bucketHit table4) (downCost.drop 18) 3 39747532 8049772 = false := by
  change scan (bucketHit table4) (12039615 :: downCost.drop 19) 3 39747532 8049772 = false
  exact scan_reassemble (bucketHit table4) 12039615 (downCost.drop 19) 3 39747532 8049772
    (by decide) (by decide) checkDown4chunk39 checkDown4chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk42 :
    scan (bucketHit table4) (downCost.drop 18) 2 28206181 19591123 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk43 :
    scan (bucketHit table4) (downCost.drop 17) 3 39747532 8049772 = false := by
  change scan (bucketHit table4) (11541351 :: downCost.drop 18) 3 39747532 8049772 = false
  exact scan_reassemble (bucketHit table4) 11541351 (downCost.drop 18) 3 39747532 8049772
    (by decide) (by decide) checkDown4chunk41 checkDown4chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk44 :
    scan (bucketHit table4) (downCost.drop 17) 2 28318686 19478618 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk45 :
    scan (bucketHit table4) (downCost.drop 16) 3 39747532 8049772 = false := by
  change scan (bucketHit table4) (11428846 :: downCost.drop 17) 3 39747532 8049772 = false
  exact scan_reassemble (bucketHit table4) 11428846 (downCost.drop 17) 3 39747532 8049772
    (by decide) (by decide) checkDown4chunk43 checkDown4chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk46 :
    scan (bucketHit table4) (downCost.drop 16) 2 28684051 19113253 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk47 :
    scan (bucketHit table4) (downCost.drop 15) 3 39747532 8049772 = false := by
  change scan (bucketHit table4) (11063481 :: downCost.drop 16) 3 39747532 8049772 = false
  exact scan_reassemble (bucketHit table4) 11063481 (downCost.drop 16) 3 39747532 8049772
    (by decide) (by decide) checkDown4chunk45 checkDown4chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk48 :
    scan (bucketHit table4) (downCost.drop 15) 2 29093795 18703509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk49 :
    scan (bucketHit table4) (downCost.drop 14) 3 39747532 8049772 = false := by
  change scan (bucketHit table4) (10653737 :: downCost.drop 15) 3 39747532 8049772 = false
  exact scan_reassemble (bucketHit table4) 10653737 (downCost.drop 15) 3 39747532 8049772
    (by decide) (by decide) checkDown4chunk47 checkDown4chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk50 :
    scan (bucketHit table4) (downCost.drop 14) 2 29393314 18403990 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk51 :
    scan (bucketHit table4) (downCost.drop 13) 3 39747532 8049772 = false := by
  change scan (bucketHit table4) (10354218 :: downCost.drop 14) 3 39747532 8049772 = false
  exact scan_reassemble (bucketHit table4) 10354218 (downCost.drop 14) 3 39747532 8049772
    (by decide) (by decide) checkDown4chunk49 checkDown4chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk52 :
    scan (bucketHit table4) (downCost.drop 13) 2 29884767 17912537 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk53 :
    scan (bucketHit table4) (downCost.drop 12) 3 39747532 8049772 = false := by
  change scan (bucketHit table4) (9862765 :: downCost.drop 13) 3 39747532 8049772 = false
  exact scan_reassemble (bucketHit table4) 9862765 (downCost.drop 13) 3 39747532 8049772
    (by decide) (by decide) checkDown4chunk51 checkDown4chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk54 :
    scan (bucketHit table4) (downCost.drop 12) 2 30430103 17367201 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk55 :
    scan (bucketHit table4) (downCost.drop 11) 3 39747532 8049772 = false := by
  change scan (bucketHit table4) (9317429 :: downCost.drop 12) 3 39747532 8049772 = false
  exact scan_reassemble (bucketHit table4) 9317429 (downCost.drop 12) 3 39747532 8049772
    (by decide) (by decide) checkDown4chunk53 checkDown4chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk56 :
    scan (bucketHit table4) (downCost.drop 11) 2 30624509 17172795 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk57 :
    scan (bucketHit table4) (downCost.drop 10) 3 39747532 8049772 = false := by
  change scan (bucketHit table4) (9123023 :: downCost.drop 11) 3 39747532 8049772 = false
  exact scan_reassemble (bucketHit table4) 9123023 (downCost.drop 11) 3 39747532 8049772
    (by decide) (by decide) checkDown4chunk55 checkDown4chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk58 :
    scan (bucketHit table4) (downCost.drop 9) 4 47797304 0 = false := by
  change scan (bucketHit table4) (8049772 :: downCost.drop 10) 4 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 8049772 (downCost.drop 10) 4 47797304 0
    (by decide) (by decide) checkDown4chunk34 checkDown4chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk59 :
    scan (bucketHit table4) (downCost.drop 21) 3 39983468 7813836 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk60 :
    scan (bucketHit table4) (downCost.drop 21) 2 27615515 20181789 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk61 :
    scan (bucketHit table4) (downCost.drop 20) 3 39983468 7813836 = false := by
  change scan (bucketHit table4) (12367953 :: downCost.drop 21) 3 39983468 7813836 = false
  exact scan_reassemble (bucketHit table4) 12367953 (downCost.drop 21) 3 39983468 7813836
    (by decide) (by decide) checkDown4chunk59 checkDown4chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk62 :
    scan (bucketHit table4) (downCost.drop 20) 2 27856246 19941058 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk63 :
    scan (bucketHit table4) (downCost.drop 19) 3 39983468 7813836 = false := by
  change scan (bucketHit table4) (12127222 :: downCost.drop 20) 3 39983468 7813836 = false
  exact scan_reassemble (bucketHit table4) 12127222 (downCost.drop 20) 3 39983468 7813836
    (by decide) (by decide) checkDown4chunk61 checkDown4chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk64 :
    scan (bucketHit table4) (downCost.drop 19) 2 27943853 19853451 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk65 :
    scan (bucketHit table4) (downCost.drop 18) 3 39983468 7813836 = false := by
  change scan (bucketHit table4) (12039615 :: downCost.drop 19) 3 39983468 7813836 = false
  exact scan_reassemble (bucketHit table4) 12039615 (downCost.drop 19) 3 39983468 7813836
    (by decide) (by decide) checkDown4chunk63 checkDown4chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk66 :
    scan (bucketHit table4) (downCost.drop 18) 2 28442117 19355187 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk67 :
    scan (bucketHit table4) (downCost.drop 17) 3 39983468 7813836 = false := by
  change scan (bucketHit table4) (11541351 :: downCost.drop 18) 3 39983468 7813836 = false
  exact scan_reassemble (bucketHit table4) 11541351 (downCost.drop 18) 3 39983468 7813836
    (by decide) (by decide) checkDown4chunk65 checkDown4chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk68 :
    scan (bucketHit table4) (downCost.drop 17) 2 28554622 19242682 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk69 :
    scan (bucketHit table4) (downCost.drop 16) 3 39983468 7813836 = false := by
  change scan (bucketHit table4) (11428846 :: downCost.drop 17) 3 39983468 7813836 = false
  exact scan_reassemble (bucketHit table4) 11428846 (downCost.drop 17) 3 39983468 7813836
    (by decide) (by decide) checkDown4chunk67 checkDown4chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk70 :
    scan (bucketHit table4) (downCost.drop 16) 2 28919987 18877317 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk71 :
    scan (bucketHit table4) (downCost.drop 15) 3 39983468 7813836 = false := by
  change scan (bucketHit table4) (11063481 :: downCost.drop 16) 3 39983468 7813836 = false
  exact scan_reassemble (bucketHit table4) 11063481 (downCost.drop 16) 3 39983468 7813836
    (by decide) (by decide) checkDown4chunk69 checkDown4chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk72 :
    scan (bucketHit table4) (downCost.drop 15) 2 29329731 18467573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk73 :
    scan (bucketHit table4) (downCost.drop 14) 3 39983468 7813836 = false := by
  change scan (bucketHit table4) (10653737 :: downCost.drop 15) 3 39983468 7813836 = false
  exact scan_reassemble (bucketHit table4) 10653737 (downCost.drop 15) 3 39983468 7813836
    (by decide) (by decide) checkDown4chunk71 checkDown4chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk74 :
    scan (bucketHit table4) (downCost.drop 14) 2 29629250 18168054 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk75 :
    scan (bucketHit table4) (downCost.drop 13) 3 39983468 7813836 = false := by
  change scan (bucketHit table4) (10354218 :: downCost.drop 14) 3 39983468 7813836 = false
  exact scan_reassemble (bucketHit table4) 10354218 (downCost.drop 14) 3 39983468 7813836
    (by decide) (by decide) checkDown4chunk73 checkDown4chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk76 :
    scan (bucketHit table4) (downCost.drop 13) 2 30120703 17676601 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk77 :
    scan (bucketHit table4) (downCost.drop 12) 3 39983468 7813836 = false := by
  change scan (bucketHit table4) (9862765 :: downCost.drop 13) 3 39983468 7813836 = false
  exact scan_reassemble (bucketHit table4) 9862765 (downCost.drop 13) 3 39983468 7813836
    (by decide) (by decide) checkDown4chunk75 checkDown4chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk78 :
    scan (bucketHit table4) (downCost.drop 12) 2 30666039 17131265 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk79 :
    scan (bucketHit table4) (downCost.drop 11) 3 39983468 7813836 = false := by
  change scan (bucketHit table4) (9317429 :: downCost.drop 12) 3 39983468 7813836 = false
  exact scan_reassemble (bucketHit table4) 9317429 (downCost.drop 12) 3 39983468 7813836
    (by decide) (by decide) checkDown4chunk77 checkDown4chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk80 :
    scan (bucketHit table4) (downCost.drop 11) 2 30860445 16936859 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk81 :
    scan (bucketHit table4) (downCost.drop 10) 3 39983468 7813836 = false := by
  change scan (bucketHit table4) (9123023 :: downCost.drop 11) 3 39983468 7813836 = false
  exact scan_reassemble (bucketHit table4) 9123023 (downCost.drop 11) 3 39983468 7813836
    (by decide) (by decide) checkDown4chunk79 checkDown4chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk82 :
    scan (bucketHit table4) (downCost.drop 10) 2 31933696 15863608 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk83 :
    scan (bucketHit table4) (downCost.drop 9) 3 39983468 7813836 = false := by
  change scan (bucketHit table4) (8049772 :: downCost.drop 10) 3 39983468 7813836 = false
  exact scan_reassemble (bucketHit table4) 8049772 (downCost.drop 10) 3 39983468 7813836
    (by decide) (by decide) checkDown4chunk81 checkDown4chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk84 :
    scan (bucketHit table4) (downCost.drop 8) 4 47797304 0 = false := by
  change scan (bucketHit table4) (7813836 :: downCost.drop 9) 4 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 7813836 (downCost.drop 9) 4 47797304 0
    (by decide) (by decide) checkDown4chunk58 checkDown4chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk85 :
    scan (bucketHit table4) (downCost.drop 26) 3 40477845 7319459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk86 :
    scan (bucketHit table4) (downCost.drop 26) 2 27351771 20445533 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk87 :
    scan (bucketHit table4) (downCost.drop 25) 3 40477845 7319459 = false := by
  change scan (bucketHit table4) (13126074 :: downCost.drop 26) 3 40477845 7319459 = false
  exact scan_reassemble (bucketHit table4) 13126074 (downCost.drop 26) 3 40477845 7319459
    (by decide) (by decide) checkDown4chunk85 checkDown4chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk88 :
    scan (bucketHit table4) (downCost.drop 25) 2 27428974 20368330 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk89 :
    scan (bucketHit table4) (downCost.drop 24) 3 40477845 7319459 = false := by
  change scan (bucketHit table4) (13048871 :: downCost.drop 25) 3 40477845 7319459 = false
  exact scan_reassemble (bucketHit table4) 13048871 (downCost.drop 25) 3 40477845 7319459
    (by decide) (by decide) checkDown4chunk87 checkDown4chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk90 :
    scan (bucketHit table4) (downCost.drop 24) 2 27470968 20326336 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk91 :
    scan (bucketHit table4) (downCost.drop 23) 3 40477845 7319459 = false := by
  change scan (bucketHit table4) (13006877 :: downCost.drop 24) 3 40477845 7319459 = false
  exact scan_reassemble (bucketHit table4) 13006877 (downCost.drop 24) 3 40477845 7319459
    (by decide) (by decide) checkDown4chunk89 checkDown4chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk92 :
    scan (bucketHit table4) (downCost.drop 23) 2 27562173 20235131 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk93 :
    scan (bucketHit table4) (downCost.drop 22) 3 40477845 7319459 = false := by
  change scan (bucketHit table4) (12915672 :: downCost.drop 23) 3 40477845 7319459 = false
  exact scan_reassemble (bucketHit table4) 12915672 (downCost.drop 23) 3 40477845 7319459
    (by decide) (by decide) checkDown4chunk91 checkDown4chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk94 :
    scan (bucketHit table4) (downCost.drop 22) 2 27966745 19830559 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk95 :
    scan (bucketHit table4) (downCost.drop 21) 3 40477845 7319459 = false := by
  change scan (bucketHit table4) (12511100 :: downCost.drop 22) 3 40477845 7319459 = false
  exact scan_reassemble (bucketHit table4) 12511100 (downCost.drop 22) 3 40477845 7319459
    (by decide) (by decide) checkDown4chunk93 checkDown4chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk96 :
    scan (bucketHit table4) (downCost.drop 21) 2 28109892 19687412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk97 :
    scan (bucketHit table4) (downCost.drop 20) 3 40477845 7319459 = false := by
  change scan (bucketHit table4) (12367953 :: downCost.drop 21) 3 40477845 7319459 = false
  exact scan_reassemble (bucketHit table4) 12367953 (downCost.drop 21) 3 40477845 7319459
    (by decide) (by decide) checkDown4chunk95 checkDown4chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk98 :
    scan (bucketHit table4) (downCost.drop 20) 2 28350623 19446681 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk99 :
    scan (bucketHit table4) (downCost.drop 19) 3 40477845 7319459 = false := by
  change scan (bucketHit table4) (12127222 :: downCost.drop 20) 3 40477845 7319459 = false
  exact scan_reassemble (bucketHit table4) 12127222 (downCost.drop 20) 3 40477845 7319459
    (by decide) (by decide) checkDown4chunk97 checkDown4chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk100 :
    scan (bucketHit table4) (downCost.drop 19) 2 28438230 19359074 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk101 :
    scan (bucketHit table4) (downCost.drop 18) 3 40477845 7319459 = false := by
  change scan (bucketHit table4) (12039615 :: downCost.drop 19) 3 40477845 7319459 = false
  exact scan_reassemble (bucketHit table4) 12039615 (downCost.drop 19) 3 40477845 7319459
    (by decide) (by decide) checkDown4chunk99 checkDown4chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk102 :
    scan (bucketHit table4) (downCost.drop 18) 2 28936494 18860810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk103 :
    scan (bucketHit table4) (downCost.drop 17) 3 40477845 7319459 = false := by
  change scan (bucketHit table4) (11541351 :: downCost.drop 18) 3 40477845 7319459 = false
  exact scan_reassemble (bucketHit table4) 11541351 (downCost.drop 18) 3 40477845 7319459
    (by decide) (by decide) checkDown4chunk101 checkDown4chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk104 :
    scan (bucketHit table4) (downCost.drop 17) 2 29048999 18748305 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk105 :
    scan (bucketHit table4) (downCost.drop 16) 3 40477845 7319459 = false := by
  change scan (bucketHit table4) (11428846 :: downCost.drop 17) 3 40477845 7319459 = false
  exact scan_reassemble (bucketHit table4) 11428846 (downCost.drop 17) 3 40477845 7319459
    (by decide) (by decide) checkDown4chunk103 checkDown4chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk106 :
    scan (bucketHit table4) (downCost.drop 16) 2 29414364 18382940 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk107 :
    scan (bucketHit table4) (downCost.drop 15) 3 40477845 7319459 = false := by
  change scan (bucketHit table4) (11063481 :: downCost.drop 16) 3 40477845 7319459 = false
  exact scan_reassemble (bucketHit table4) 11063481 (downCost.drop 16) 3 40477845 7319459
    (by decide) (by decide) checkDown4chunk105 checkDown4chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk108 :
    scan (bucketHit table4) (downCost.drop 15) 2 29824108 17973196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk109 :
    scan (bucketHit table4) (downCost.drop 14) 3 40477845 7319459 = false := by
  change scan (bucketHit table4) (10653737 :: downCost.drop 15) 3 40477845 7319459 = false
  exact scan_reassemble (bucketHit table4) 10653737 (downCost.drop 15) 3 40477845 7319459
    (by decide) (by decide) checkDown4chunk107 checkDown4chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk110 :
    scan (bucketHit table4) (downCost.drop 14) 2 30123627 17673677 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk111 :
    scan (bucketHit table4) (downCost.drop 13) 3 40477845 7319459 = false := by
  change scan (bucketHit table4) (10354218 :: downCost.drop 14) 3 40477845 7319459 = false
  exact scan_reassemble (bucketHit table4) 10354218 (downCost.drop 14) 3 40477845 7319459
    (by decide) (by decide) checkDown4chunk109 checkDown4chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk112 :
    scan (bucketHit table4) (downCost.drop 13) 2 30615080 17182224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk113 :
    scan (bucketHit table4) (downCost.drop 12) 3 40477845 7319459 = false := by
  change scan (bucketHit table4) (9862765 :: downCost.drop 13) 3 40477845 7319459 = false
  exact scan_reassemble (bucketHit table4) 9862765 (downCost.drop 13) 3 40477845 7319459
    (by decide) (by decide) checkDown4chunk111 checkDown4chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk114 :
    scan (bucketHit table4) (downCost.drop 12) 2 31160416 16636888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk115 :
    scan (bucketHit table4) (downCost.drop 11) 3 40477845 7319459 = false := by
  change scan (bucketHit table4) (9317429 :: downCost.drop 12) 3 40477845 7319459 = false
  exact scan_reassemble (bucketHit table4) 9317429 (downCost.drop 12) 3 40477845 7319459
    (by decide) (by decide) checkDown4chunk113 checkDown4chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk116 :
    scan (bucketHit table4) (downCost.drop 11) 2 31354822 16442482 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk117 :
    scan (bucketHit table4) (downCost.drop 10) 3 40477845 7319459 = false := by
  change scan (bucketHit table4) (9123023 :: downCost.drop 11) 3 40477845 7319459 = false
  exact scan_reassemble (bucketHit table4) 9123023 (downCost.drop 11) 3 40477845 7319459
    (by decide) (by decide) checkDown4chunk115 checkDown4chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk118 :
    scan (bucketHit table4) (downCost.drop 10) 2 32428073 15369231 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk119 :
    scan (bucketHit table4) (downCost.drop 9) 3 40477845 7319459 = false := by
  change scan (bucketHit table4) (8049772 :: downCost.drop 10) 3 40477845 7319459 = false
  exact scan_reassemble (bucketHit table4) 8049772 (downCost.drop 10) 3 40477845 7319459
    (by decide) (by decide) checkDown4chunk117 checkDown4chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk120 :
    scan (bucketHit table4) (downCost.drop 9) 2 32664009 15133295 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk121 :
    scan (bucketHit table4) (downCost.drop 8) 3 40477845 7319459 = false := by
  change scan (bucketHit table4) (7813836 :: downCost.drop 9) 3 40477845 7319459 = false
  exact scan_reassemble (bucketHit table4) 7813836 (downCost.drop 9) 3 40477845 7319459
    (by decide) (by decide) checkDown4chunk119 checkDown4chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk122 :
    scan (bucketHit table4) (downCost.drop 7) 4 47797304 0 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 4 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 4 47797304 0
    (by decide) (by decide) checkDown4chunk84 checkDown4chunk121

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk123 :
    scan (bucketHit table4) (downCost.drop 30) 3 40736598 7060706 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk124 :
    scan (bucketHit table4) (downCost.drop 30) 2 27339305 20457999 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk125 :
    scan (bucketHit table4) (downCost.drop 29) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (13397293 :: downCost.drop 30) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 13397293 (downCost.drop 30) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk123 checkDown4chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk126 :
    scan (bucketHit table4) (downCost.drop 29) 2 27402988 20394316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk127 :
    scan (bucketHit table4) (downCost.drop 28) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (13333610 :: downCost.drop 29) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 13333610 (downCost.drop 29) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk125 checkDown4chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk128 :
    scan (bucketHit table4) (downCost.drop 28) 2 27510434 20286870 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk129 :
    scan (bucketHit table4) (downCost.drop 27) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (13226164 :: downCost.drop 28) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 13226164 (downCost.drop 28) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk127 checkDown4chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk130 :
    scan (bucketHit table4) (downCost.drop 27) 2 27575147 20222157 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk131 :
    scan (bucketHit table4) (downCost.drop 26) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (13161451 :: downCost.drop 27) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 13161451 (downCost.drop 27) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk129 checkDown4chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk132 :
    scan (bucketHit table4) (downCost.drop 26) 2 27610524 20186780 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk133 :
    scan (bucketHit table4) (downCost.drop 25) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (13126074 :: downCost.drop 26) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 13126074 (downCost.drop 26) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk131 checkDown4chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk134 :
    scan (bucketHit table4) (downCost.drop 25) 2 27687727 20109577 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk135 :
    scan (bucketHit table4) (downCost.drop 24) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (13048871 :: downCost.drop 25) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 13048871 (downCost.drop 25) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk133 checkDown4chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk136 :
    scan (bucketHit table4) (downCost.drop 24) 2 27729721 20067583 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk137 :
    scan (bucketHit table4) (downCost.drop 23) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (13006877 :: downCost.drop 24) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 13006877 (downCost.drop 24) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk135 checkDown4chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk138 :
    scan (bucketHit table4) (downCost.drop 23) 2 27820926 19976378 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk139 :
    scan (bucketHit table4) (downCost.drop 22) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (12915672 :: downCost.drop 23) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 12915672 (downCost.drop 23) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk137 checkDown4chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk140 :
    scan (bucketHit table4) (downCost.drop 22) 2 28225498 19571806 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk141 :
    scan (bucketHit table4) (downCost.drop 21) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (12511100 :: downCost.drop 22) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 12511100 (downCost.drop 22) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk139 checkDown4chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk142 :
    scan (bucketHit table4) (downCost.drop 21) 2 28368645 19428659 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk143 :
    scan (bucketHit table4) (downCost.drop 20) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (12367953 :: downCost.drop 21) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 12367953 (downCost.drop 21) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk141 checkDown4chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk144 :
    scan (bucketHit table4) (downCost.drop 20) 2 28609376 19187928 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk145 :
    scan (bucketHit table4) (downCost.drop 19) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (12127222 :: downCost.drop 20) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 12127222 (downCost.drop 20) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk143 checkDown4chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk146 :
    scan (bucketHit table4) (downCost.drop 19) 2 28696983 19100321 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk147 :
    scan (bucketHit table4) (downCost.drop 18) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (12039615 :: downCost.drop 19) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 12039615 (downCost.drop 19) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk145 checkDown4chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk148 :
    scan (bucketHit table4) (downCost.drop 18) 2 29195247 18602057 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk149 :
    scan (bucketHit table4) (downCost.drop 17) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (11541351 :: downCost.drop 18) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 11541351 (downCost.drop 18) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk147 checkDown4chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk150 :
    scan (bucketHit table4) (downCost.drop 17) 2 29307752 18489552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk151 :
    scan (bucketHit table4) (downCost.drop 16) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (11428846 :: downCost.drop 17) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 11428846 (downCost.drop 17) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk149 checkDown4chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk152 :
    scan (bucketHit table4) (downCost.drop 16) 2 29673117 18124187 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk153 :
    scan (bucketHit table4) (downCost.drop 15) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (11063481 :: downCost.drop 16) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 11063481 (downCost.drop 16) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk151 checkDown4chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk154 :
    scan (bucketHit table4) (downCost.drop 15) 2 30082861 17714443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk155 :
    scan (bucketHit table4) (downCost.drop 14) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (10653737 :: downCost.drop 15) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 10653737 (downCost.drop 15) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk153 checkDown4chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk156 :
    scan (bucketHit table4) (downCost.drop 14) 2 30382380 17414924 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk157 :
    scan (bucketHit table4) (downCost.drop 13) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (10354218 :: downCost.drop 14) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 10354218 (downCost.drop 14) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk155 checkDown4chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk158 :
    scan (bucketHit table4) (downCost.drop 13) 2 30873833 16923471 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk159 :
    scan (bucketHit table4) (downCost.drop 12) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (9862765 :: downCost.drop 13) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 9862765 (downCost.drop 13) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk157 checkDown4chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk160 :
    scan (bucketHit table4) (downCost.drop 12) 2 31419169 16378135 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk161 :
    scan (bucketHit table4) (downCost.drop 11) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (9317429 :: downCost.drop 12) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 9317429 (downCost.drop 12) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk159 checkDown4chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk162 :
    scan (bucketHit table4) (downCost.drop 11) 2 31613575 16183729 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk163 :
    scan (bucketHit table4) (downCost.drop 10) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (9123023 :: downCost.drop 11) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 9123023 (downCost.drop 11) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk161 checkDown4chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk164 :
    scan (bucketHit table4) (downCost.drop 10) 2 32686826 15110478 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk165 :
    scan (bucketHit table4) (downCost.drop 9) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (8049772 :: downCost.drop 10) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 8049772 (downCost.drop 10) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk163 checkDown4chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk166 :
    scan (bucketHit table4) (downCost.drop 9) 2 32922762 14874542 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk167 :
    scan (bucketHit table4) (downCost.drop 8) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (7813836 :: downCost.drop 9) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 7813836 (downCost.drop 9) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk165 checkDown4chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk168 :
    scan (bucketHit table4) (downCost.drop 8) 2 33417139 14380165 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk169 :
    scan (bucketHit table4) (downCost.drop 7) 3 40736598 7060706 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 3 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 3 40736598 7060706
    (by decide) (by decide) checkDown4chunk167 checkDown4chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk170 :
    scan (bucketHit table4) (downCost.drop 6) 4 47797304 0 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 4 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 4 47797304 0
    (by decide) (by decide) checkDown4chunk122 checkDown4chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk171 :
    scan (bucketHit table4) (downCost.drop 32) 3 42461099 5336205 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk172 :
    scan (bucketHit table4) (downCost.drop 32) 2 28984389 18812915 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk173 :
    scan (bucketHit table4) (downCost.drop 31) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (13476710 :: downCost.drop 32) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 13476710 (downCost.drop 32) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk171 checkDown4chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk174 :
    scan (bucketHit table4) (downCost.drop 31) 2 29028355 18768949 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk175 :
    scan (bucketHit table4) (downCost.drop 30) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (13432744 :: downCost.drop 31) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 13432744 (downCost.drop 31) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk173 checkDown4chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk176 :
    scan (bucketHit table4) (downCost.drop 30) 2 29063806 18733498 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk177 :
    scan (bucketHit table4) (downCost.drop 29) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (13397293 :: downCost.drop 30) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 13397293 (downCost.drop 30) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk175 checkDown4chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk178 :
    scan (bucketHit table4) (downCost.drop 29) 2 29127489 18669815 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk179 :
    scan (bucketHit table4) (downCost.drop 28) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (13333610 :: downCost.drop 29) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 13333610 (downCost.drop 29) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk177 checkDown4chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk180 :
    scan (bucketHit table4) (downCost.drop 28) 2 29234935 18562369 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk181 :
    scan (bucketHit table4) (downCost.drop 27) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (13226164 :: downCost.drop 28) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 13226164 (downCost.drop 28) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk179 checkDown4chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk182 :
    scan (bucketHit table4) (downCost.drop 27) 2 29299648 18497656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk183 :
    scan (bucketHit table4) (downCost.drop 26) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (13161451 :: downCost.drop 27) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 13161451 (downCost.drop 27) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk181 checkDown4chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk184 :
    scan (bucketHit table4) (downCost.drop 26) 2 29335025 18462279 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk185 :
    scan (bucketHit table4) (downCost.drop 25) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (13126074 :: downCost.drop 26) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 13126074 (downCost.drop 26) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk183 checkDown4chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk186 :
    scan (bucketHit table4) (downCost.drop 25) 2 29412228 18385076 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk187 :
    scan (bucketHit table4) (downCost.drop 24) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (13048871 :: downCost.drop 25) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 13048871 (downCost.drop 25) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk185 checkDown4chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk188 :
    scan (bucketHit table4) (downCost.drop 24) 2 29454222 18343082 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk189 :
    scan (bucketHit table4) (downCost.drop 23) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (13006877 :: downCost.drop 24) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 13006877 (downCost.drop 24) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk187 checkDown4chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk190 :
    scan (bucketHit table4) (downCost.drop 23) 2 29545427 18251877 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk191 :
    scan (bucketHit table4) (downCost.drop 22) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (12915672 :: downCost.drop 23) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 12915672 (downCost.drop 23) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk189 checkDown4chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk192 :
    scan (bucketHit table4) (downCost.drop 22) 2 29949999 17847305 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk193 :
    scan (bucketHit table4) (downCost.drop 21) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (12511100 :: downCost.drop 22) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 12511100 (downCost.drop 22) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk191 checkDown4chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk194 :
    scan (bucketHit table4) (downCost.drop 21) 2 30093146 17704158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk195 :
    scan (bucketHit table4) (downCost.drop 20) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (12367953 :: downCost.drop 21) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 12367953 (downCost.drop 21) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk193 checkDown4chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk196 :
    scan (bucketHit table4) (downCost.drop 20) 2 30333877 17463427 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk197 :
    scan (bucketHit table4) (downCost.drop 19) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (12127222 :: downCost.drop 20) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 12127222 (downCost.drop 20) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk195 checkDown4chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk198 :
    scan (bucketHit table4) (downCost.drop 19) 2 30421484 17375820 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk199 :
    scan (bucketHit table4) (downCost.drop 18) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (12039615 :: downCost.drop 19) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 12039615 (downCost.drop 19) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk197 checkDown4chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk200 :
    scan (bucketHit table4) (downCost.drop 18) 2 30919748 16877556 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk201 :
    scan (bucketHit table4) (downCost.drop 17) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (11541351 :: downCost.drop 18) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 11541351 (downCost.drop 18) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk199 checkDown4chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk202 :
    scan (bucketHit table4) (downCost.drop 17) 2 31032253 16765051 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk203 :
    scan (bucketHit table4) (downCost.drop 16) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (11428846 :: downCost.drop 17) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 11428846 (downCost.drop 17) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk201 checkDown4chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk204 :
    scan (bucketHit table4) (downCost.drop 16) 2 31397618 16399686 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk205 :
    scan (bucketHit table4) (downCost.drop 15) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (11063481 :: downCost.drop 16) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 11063481 (downCost.drop 16) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk203 checkDown4chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk206 :
    scan (bucketHit table4) (downCost.drop 15) 2 31807362 15989942 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk207 :
    scan (bucketHit table4) (downCost.drop 14) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (10653737 :: downCost.drop 15) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 10653737 (downCost.drop 15) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk205 checkDown4chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk208 :
    scan (bucketHit table4) (downCost.drop 14) 2 32106881 15690423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk209 :
    scan (bucketHit table4) (downCost.drop 13) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (10354218 :: downCost.drop 14) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 10354218 (downCost.drop 14) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk207 checkDown4chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk210 :
    scan (bucketHit table4) (downCost.drop 13) 2 32598334 15198970 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk211 :
    scan (bucketHit table4) (downCost.drop 12) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (9862765 :: downCost.drop 13) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 9862765 (downCost.drop 13) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk209 checkDown4chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk212 :
    scan (bucketHit table4) (downCost.drop 12) 2 33143670 14653634 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk213 :
    scan (bucketHit table4) (downCost.drop 11) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (9317429 :: downCost.drop 12) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 9317429 (downCost.drop 12) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk211 checkDown4chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk214 :
    scan (bucketHit table4) (downCost.drop 11) 2 33338076 14459228 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk215 :
    scan (bucketHit table4) (downCost.drop 10) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (9123023 :: downCost.drop 11) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 9123023 (downCost.drop 11) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk213 checkDown4chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk216 :
    scan (bucketHit table4) (downCost.drop 10) 2 34411327 13385977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk217 :
    scan (bucketHit table4) (downCost.drop 9) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (8049772 :: downCost.drop 10) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 8049772 (downCost.drop 10) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk215 checkDown4chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk218 :
    scan (bucketHit table4) (downCost.drop 9) 2 34647263 13150041 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk219 :
    scan (bucketHit table4) (downCost.drop 8) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (7813836 :: downCost.drop 9) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 7813836 (downCost.drop 9) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk217 checkDown4chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk220 :
    scan (bucketHit table4) (downCost.drop 8) 2 35141640 12655664 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk221 :
    scan (bucketHit table4) (downCost.drop 7) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk219 checkDown4chunk220

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk222 :
    scan (bucketHit table4) (downCost.drop 8) 2 35400393 12396911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk223 :
    scan (bucketHit table4) (downCost.drop 8) 1 28080934 19716370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk224 :
    scan (bucketHit table4) (downCost.drop 7) 2 35400393 12396911 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 35400393 12396911 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 35400393 12396911
    (by decide) (by decide) checkDown4chunk222 checkDown4chunk223

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk225 :
    scan (bucketHit table4) (downCost.drop 6) 3 42461099 5336205 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 3 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 3 42461099 5336205
    (by decide) (by decide) checkDown4chunk221 checkDown4chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk226 :
    scan (bucketHit table4) (downCost.drop 5) 4 47797304 0 = false := by
  change scan (bucketHit table4) (5336205 :: downCost.drop 6) 4 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 5336205 (downCost.drop 6) 4 47797304 0
    (by decide) (by decide) checkDown4chunk170 checkDown4chunk225

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk227 :
    scan (bucketHit table4) (downCost.drop 32) 3 44506324 3290980 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk228 :
    scan (bucketHit table4) (downCost.drop 32) 2 31029614 16767690 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk229 :
    scan (bucketHit table4) (downCost.drop 31) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (13476710 :: downCost.drop 32) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 13476710 (downCost.drop 32) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk227 checkDown4chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk230 :
    scan (bucketHit table4) (downCost.drop 31) 2 31073580 16723724 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk231 :
    scan (bucketHit table4) (downCost.drop 30) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (13432744 :: downCost.drop 31) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 13432744 (downCost.drop 31) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk229 checkDown4chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk232 :
    scan (bucketHit table4) (downCost.drop 30) 2 31109031 16688273 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk233 :
    scan (bucketHit table4) (downCost.drop 29) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (13397293 :: downCost.drop 30) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 13397293 (downCost.drop 30) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk231 checkDown4chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk234 :
    scan (bucketHit table4) (downCost.drop 29) 2 31172714 16624590 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk235 :
    scan (bucketHit table4) (downCost.drop 28) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (13333610 :: downCost.drop 29) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 13333610 (downCost.drop 29) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk233 checkDown4chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk236 :
    scan (bucketHit table4) (downCost.drop 28) 2 31280160 16517144 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk237 :
    scan (bucketHit table4) (downCost.drop 27) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (13226164 :: downCost.drop 28) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 13226164 (downCost.drop 28) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk235 checkDown4chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk238 :
    scan (bucketHit table4) (downCost.drop 27) 2 31344873 16452431 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk239 :
    scan (bucketHit table4) (downCost.drop 26) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (13161451 :: downCost.drop 27) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 13161451 (downCost.drop 27) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk237 checkDown4chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk240 :
    scan (bucketHit table4) (downCost.drop 26) 2 31380250 16417054 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk241 :
    scan (bucketHit table4) (downCost.drop 25) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (13126074 :: downCost.drop 26) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 13126074 (downCost.drop 26) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk239 checkDown4chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk242 :
    scan (bucketHit table4) (downCost.drop 25) 2 31457453 16339851 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk243 :
    scan (bucketHit table4) (downCost.drop 24) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (13048871 :: downCost.drop 25) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 13048871 (downCost.drop 25) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk241 checkDown4chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk244 :
    scan (bucketHit table4) (downCost.drop 24) 2 31499447 16297857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk245 :
    scan (bucketHit table4) (downCost.drop 23) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (13006877 :: downCost.drop 24) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 13006877 (downCost.drop 24) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk243 checkDown4chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk246 :
    scan (bucketHit table4) (downCost.drop 23) 2 31590652 16206652 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk247 :
    scan (bucketHit table4) (downCost.drop 22) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (12915672 :: downCost.drop 23) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 12915672 (downCost.drop 23) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk245 checkDown4chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk248 :
    scan (bucketHit table4) (downCost.drop 22) 2 31995224 15802080 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk249 :
    scan (bucketHit table4) (downCost.drop 21) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (12511100 :: downCost.drop 22) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 12511100 (downCost.drop 22) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk247 checkDown4chunk248

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk250 :
    scan (bucketHit table4) (downCost.drop 21) 2 32138371 15658933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk251 :
    scan (bucketHit table4) (downCost.drop 20) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (12367953 :: downCost.drop 21) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 12367953 (downCost.drop 21) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk249 checkDown4chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk252 :
    scan (bucketHit table4) (downCost.drop 20) 2 32379102 15418202 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk253 :
    scan (bucketHit table4) (downCost.drop 19) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (12127222 :: downCost.drop 20) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 12127222 (downCost.drop 20) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk251 checkDown4chunk252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk254 :
    scan (bucketHit table4) (downCost.drop 19) 2 32466709 15330595 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk255 :
    scan (bucketHit table4) (downCost.drop 18) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (12039615 :: downCost.drop 19) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 12039615 (downCost.drop 19) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk253 checkDown4chunk254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk256 :
    scan (bucketHit table4) (downCost.drop 18) 2 32964973 14832331 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk257 :
    scan (bucketHit table4) (downCost.drop 17) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (11541351 :: downCost.drop 18) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 11541351 (downCost.drop 18) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk255 checkDown4chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk258 :
    scan (bucketHit table4) (downCost.drop 17) 2 33077478 14719826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk259 :
    scan (bucketHit table4) (downCost.drop 16) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (11428846 :: downCost.drop 17) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 11428846 (downCost.drop 17) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk257 checkDown4chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk260 :
    scan (bucketHit table4) (downCost.drop 16) 2 33442843 14354461 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk261 :
    scan (bucketHit table4) (downCost.drop 15) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (11063481 :: downCost.drop 16) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 11063481 (downCost.drop 16) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk259 checkDown4chunk260

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk262 :
    scan (bucketHit table4) (downCost.drop 15) 2 33852587 13944717 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk263 :
    scan (bucketHit table4) (downCost.drop 14) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (10653737 :: downCost.drop 15) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 10653737 (downCost.drop 15) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk261 checkDown4chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk264 :
    scan (bucketHit table4) (downCost.drop 14) 2 34152106 13645198 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk265 :
    scan (bucketHit table4) (downCost.drop 13) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (10354218 :: downCost.drop 14) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 10354218 (downCost.drop 14) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk263 checkDown4chunk264

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk266 :
    scan (bucketHit table4) (downCost.drop 13) 2 34643559 13153745 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk267 :
    scan (bucketHit table4) (downCost.drop 12) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (9862765 :: downCost.drop 13) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 9862765 (downCost.drop 13) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk265 checkDown4chunk266

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk268 :
    scan (bucketHit table4) (downCost.drop 12) 2 35188895 12608409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk269 :
    scan (bucketHit table4) (downCost.drop 11) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (9317429 :: downCost.drop 12) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 9317429 (downCost.drop 12) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk267 checkDown4chunk268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk270 :
    scan (bucketHit table4) (downCost.drop 11) 2 35383301 12414003 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk271 :
    scan (bucketHit table4) (downCost.drop 10) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (9123023 :: downCost.drop 11) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 9123023 (downCost.drop 11) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk269 checkDown4chunk270

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk272 :
    scan (bucketHit table4) (downCost.drop 10) 2 36456552 11340752 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk273 :
    scan (bucketHit table4) (downCost.drop 9) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (8049772 :: downCost.drop 10) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 8049772 (downCost.drop 10) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk271 checkDown4chunk272

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk274 :
    scan (bucketHit table4) (downCost.drop 9) 2 36692488 11104816 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk275 :
    scan (bucketHit table4) (downCost.drop 8) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (7813836 :: downCost.drop 9) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 7813836 (downCost.drop 9) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk273 checkDown4chunk274

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk276 :
    scan (bucketHit table4) (downCost.drop 8) 2 37186865 10610439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk277 :
    scan (bucketHit table4) (downCost.drop 7) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk275 checkDown4chunk276

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk278 :
    scan (bucketHit table4) (downCost.drop 8) 2 37445618 10351686 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk279 :
    scan (bucketHit table4) (downCost.drop 8) 1 30126159 17671145 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk280 :
    scan (bucketHit table4) (downCost.drop 7) 2 37445618 10351686 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 37445618 10351686 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 37445618 10351686
    (by decide) (by decide) checkDown4chunk278 checkDown4chunk279

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk281 :
    scan (bucketHit table4) (downCost.drop 6) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk277 checkDown4chunk280

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk282 :
    scan (bucketHit table4) (downCost.drop 8) 2 39170119 8627185 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk283 :
    scan (bucketHit table4) (downCost.drop 8) 1 31850660 15946644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk284 :
    scan (bucketHit table4) (downCost.drop 7) 2 39170119 8627185 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 39170119 8627185 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 39170119 8627185
    (by decide) (by decide) checkDown4chunk282 checkDown4chunk283

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk285 :
    scan (bucketHit table4) (downCost.drop 7) 1 32109413 15687891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk286 :
    scan (bucketHit table4) (downCost.drop 6) 2 39170119 8627185 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 2 39170119 8627185 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 2 39170119 8627185
    (by decide) (by decide) checkDown4chunk284 checkDown4chunk285

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk287 :
    scan (bucketHit table4) (downCost.drop 5) 3 44506324 3290980 = false := by
  change scan (bucketHit table4) (5336205 :: downCost.drop 6) 3 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 5336205 (downCost.drop 6) 3 44506324 3290980
    (by decide) (by decide) checkDown4chunk281 checkDown4chunk286

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk288 :
    scan (bucketHit table4) (downCost.drop 4) 4 47797304 0 = false := by
  change scan (bucketHit table4) (3290980 :: downCost.drop 5) 4 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 3290980 (downCost.drop 5) 4 47797304 0
    (by decide) (by decide) checkDown4chunk226 checkDown4chunk287

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk289 :
    scan (bucketHit table4) (downCost.drop 32) 3 45265759 2531545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk290 :
    scan (bucketHit table4) (downCost.drop 32) 2 31789049 16008255 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk291 :
    scan (bucketHit table4) (downCost.drop 31) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (13476710 :: downCost.drop 32) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 13476710 (downCost.drop 32) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk289 checkDown4chunk290

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk292 :
    scan (bucketHit table4) (downCost.drop 31) 2 31833015 15964289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk293 :
    scan (bucketHit table4) (downCost.drop 30) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (13432744 :: downCost.drop 31) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 13432744 (downCost.drop 31) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk291 checkDown4chunk292

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk294 :
    scan (bucketHit table4) (downCost.drop 30) 2 31868466 15928838 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk295 :
    scan (bucketHit table4) (downCost.drop 29) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (13397293 :: downCost.drop 30) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 13397293 (downCost.drop 30) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk293 checkDown4chunk294

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk296 :
    scan (bucketHit table4) (downCost.drop 29) 2 31932149 15865155 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk297 :
    scan (bucketHit table4) (downCost.drop 28) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (13333610 :: downCost.drop 29) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 13333610 (downCost.drop 29) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk295 checkDown4chunk296

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk298 :
    scan (bucketHit table4) (downCost.drop 28) 2 32039595 15757709 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk299 :
    scan (bucketHit table4) (downCost.drop 27) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (13226164 :: downCost.drop 28) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 13226164 (downCost.drop 28) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk297 checkDown4chunk298

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk300 :
    scan (bucketHit table4) (downCost.drop 27) 2 32104308 15692996 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk301 :
    scan (bucketHit table4) (downCost.drop 26) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (13161451 :: downCost.drop 27) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 13161451 (downCost.drop 27) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk299 checkDown4chunk300

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk302 :
    scan (bucketHit table4) (downCost.drop 26) 2 32139685 15657619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk303 :
    scan (bucketHit table4) (downCost.drop 25) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (13126074 :: downCost.drop 26) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 13126074 (downCost.drop 26) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk301 checkDown4chunk302

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk304 :
    scan (bucketHit table4) (downCost.drop 25) 2 32216888 15580416 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk305 :
    scan (bucketHit table4) (downCost.drop 24) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (13048871 :: downCost.drop 25) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 13048871 (downCost.drop 25) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk303 checkDown4chunk304

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk306 :
    scan (bucketHit table4) (downCost.drop 24) 2 32258882 15538422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk307 :
    scan (bucketHit table4) (downCost.drop 23) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (13006877 :: downCost.drop 24) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 13006877 (downCost.drop 24) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk305 checkDown4chunk306

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk308 :
    scan (bucketHit table4) (downCost.drop 23) 2 32350087 15447217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk309 :
    scan (bucketHit table4) (downCost.drop 22) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (12915672 :: downCost.drop 23) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 12915672 (downCost.drop 23) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk307 checkDown4chunk308

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk310 :
    scan (bucketHit table4) (downCost.drop 22) 2 32754659 15042645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk311 :
    scan (bucketHit table4) (downCost.drop 21) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (12511100 :: downCost.drop 22) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 12511100 (downCost.drop 22) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk309 checkDown4chunk310

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk312 :
    scan (bucketHit table4) (downCost.drop 21) 2 32897806 14899498 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk313 :
    scan (bucketHit table4) (downCost.drop 20) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (12367953 :: downCost.drop 21) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 12367953 (downCost.drop 21) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk311 checkDown4chunk312

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk314 :
    scan (bucketHit table4) (downCost.drop 20) 2 33138537 14658767 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk315 :
    scan (bucketHit table4) (downCost.drop 19) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (12127222 :: downCost.drop 20) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 12127222 (downCost.drop 20) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk313 checkDown4chunk314

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk316 :
    scan (bucketHit table4) (downCost.drop 19) 2 33226144 14571160 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk317 :
    scan (bucketHit table4) (downCost.drop 18) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (12039615 :: downCost.drop 19) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 12039615 (downCost.drop 19) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk315 checkDown4chunk316

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk318 :
    scan (bucketHit table4) (downCost.drop 18) 2 33724408 14072896 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk319 :
    scan (bucketHit table4) (downCost.drop 17) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (11541351 :: downCost.drop 18) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 11541351 (downCost.drop 18) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk317 checkDown4chunk318

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk320 :
    scan (bucketHit table4) (downCost.drop 17) 2 33836913 13960391 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk321 :
    scan (bucketHit table4) (downCost.drop 16) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (11428846 :: downCost.drop 17) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 11428846 (downCost.drop 17) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk319 checkDown4chunk320

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk322 :
    scan (bucketHit table4) (downCost.drop 16) 2 34202278 13595026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk323 :
    scan (bucketHit table4) (downCost.drop 15) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (11063481 :: downCost.drop 16) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 11063481 (downCost.drop 16) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk321 checkDown4chunk322

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk324 :
    scan (bucketHit table4) (downCost.drop 15) 2 34612022 13185282 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk325 :
    scan (bucketHit table4) (downCost.drop 14) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (10653737 :: downCost.drop 15) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 10653737 (downCost.drop 15) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk323 checkDown4chunk324

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk326 :
    scan (bucketHit table4) (downCost.drop 14) 2 34911541 12885763 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk327 :
    scan (bucketHit table4) (downCost.drop 13) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (10354218 :: downCost.drop 14) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 10354218 (downCost.drop 14) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk325 checkDown4chunk326

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk328 :
    scan (bucketHit table4) (downCost.drop 13) 2 35402994 12394310 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk329 :
    scan (bucketHit table4) (downCost.drop 12) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (9862765 :: downCost.drop 13) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 9862765 (downCost.drop 13) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk327 checkDown4chunk328

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk330 :
    scan (bucketHit table4) (downCost.drop 12) 2 35948330 11848974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk331 :
    scan (bucketHit table4) (downCost.drop 11) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (9317429 :: downCost.drop 12) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 9317429 (downCost.drop 12) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk329 checkDown4chunk330

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk332 :
    scan (bucketHit table4) (downCost.drop 11) 2 36142736 11654568 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk333 :
    scan (bucketHit table4) (downCost.drop 10) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (9123023 :: downCost.drop 11) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 9123023 (downCost.drop 11) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk331 checkDown4chunk332

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk334 :
    scan (bucketHit table4) (downCost.drop 10) 2 37215987 10581317 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk335 :
    scan (bucketHit table4) (downCost.drop 9) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (8049772 :: downCost.drop 10) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 8049772 (downCost.drop 10) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk333 checkDown4chunk334

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk336 :
    scan (bucketHit table4) (downCost.drop 9) 2 37451923 10345381 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk337 :
    scan (bucketHit table4) (downCost.drop 8) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (7813836 :: downCost.drop 9) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 7813836 (downCost.drop 9) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk335 checkDown4chunk336

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk338 :
    scan (bucketHit table4) (downCost.drop 8) 2 37946300 9851004 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk339 :
    scan (bucketHit table4) (downCost.drop 7) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk337 checkDown4chunk338

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk340 :
    scan (bucketHit table4) (downCost.drop 8) 2 38205053 9592251 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk341 :
    scan (bucketHit table4) (downCost.drop 8) 1 30885594 16911710 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk342 :
    scan (bucketHit table4) (downCost.drop 7) 2 38205053 9592251 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 38205053 9592251 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 38205053 9592251
    (by decide) (by decide) checkDown4chunk340 checkDown4chunk341

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk343 :
    scan (bucketHit table4) (downCost.drop 6) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk339 checkDown4chunk342

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk344 :
    scan (bucketHit table4) (downCost.drop 8) 2 39929554 7867750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk345 :
    scan (bucketHit table4) (downCost.drop 8) 1 32610095 15187209 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk346 :
    scan (bucketHit table4) (downCost.drop 7) 2 39929554 7867750 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 39929554 7867750 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 39929554 7867750
    (by decide) (by decide) checkDown4chunk344 checkDown4chunk345

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk347 :
    scan (bucketHit table4) (downCost.drop 7) 1 32868848 14928456 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk348 :
    scan (bucketHit table4) (downCost.drop 6) 2 39929554 7867750 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 2 39929554 7867750 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 2 39929554 7867750
    (by decide) (by decide) checkDown4chunk346 checkDown4chunk347

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk349 :
    scan (bucketHit table4) (downCost.drop 5) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (5336205 :: downCost.drop 6) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 5336205 (downCost.drop 6) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk343 checkDown4chunk348

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk350 :
    scan (bucketHit table4) (downCost.drop 8) 2 41974779 5822525 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk351 :
    scan (bucketHit table4) (downCost.drop 8) 1 34655320 13141984 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk352 :
    scan (bucketHit table4) (downCost.drop 7) 2 41974779 5822525 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 41974779 5822525 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 41974779 5822525
    (by decide) (by decide) checkDown4chunk350 checkDown4chunk351

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk353 :
    scan (bucketHit table4) (downCost.drop 7) 1 34914073 12883231 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk354 :
    scan (bucketHit table4) (downCost.drop 6) 2 41974779 5822525 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 2 41974779 5822525 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 2 41974779 5822525
    (by decide) (by decide) checkDown4chunk352 checkDown4chunk353

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk355 :
    scan (bucketHit table4) (downCost.drop 6) 1 36638574 11158730 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk356 :
    scan (bucketHit table4) (downCost.drop 5) 2 41974779 5822525 = false := by
  change scan (bucketHit table4) (5336205 :: downCost.drop 6) 2 41974779 5822525 = false
  exact scan_reassemble (bucketHit table4) 5336205 (downCost.drop 6) 2 41974779 5822525
    (by decide) (by decide) checkDown4chunk354 checkDown4chunk355

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk357 :
    scan (bucketHit table4) (downCost.drop 4) 3 45265759 2531545 = false := by
  change scan (bucketHit table4) (3290980 :: downCost.drop 5) 3 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 3290980 (downCost.drop 5) 3 45265759 2531545
    (by decide) (by decide) checkDown4chunk349 checkDown4chunk356

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk358 :
    scan (bucketHit table4) (downCost.drop 3) 4 47797304 0 = false := by
  change scan (bucketHit table4) (2531545 :: downCost.drop 4) 4 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 2531545 (downCost.drop 4) 4 47797304 0
    (by decide) (by decide) checkDown4chunk288 checkDown4chunk357

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk359 :
    scan (bucketHit table4) (downCost.drop 32) 3 45660845 2136459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk360 :
    scan (bucketHit table4) (downCost.drop 32) 2 32184135 15613169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk361 :
    scan (bucketHit table4) (downCost.drop 31) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (13476710 :: downCost.drop 32) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 13476710 (downCost.drop 32) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk359 checkDown4chunk360

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk362 :
    scan (bucketHit table4) (downCost.drop 31) 2 32228101 15569203 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk363 :
    scan (bucketHit table4) (downCost.drop 30) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (13432744 :: downCost.drop 31) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 13432744 (downCost.drop 31) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk361 checkDown4chunk362

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk364 :
    scan (bucketHit table4) (downCost.drop 30) 2 32263552 15533752 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk365 :
    scan (bucketHit table4) (downCost.drop 29) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (13397293 :: downCost.drop 30) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 13397293 (downCost.drop 30) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk363 checkDown4chunk364

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk366 :
    scan (bucketHit table4) (downCost.drop 29) 2 32327235 15470069 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk367 :
    scan (bucketHit table4) (downCost.drop 28) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (13333610 :: downCost.drop 29) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 13333610 (downCost.drop 29) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk365 checkDown4chunk366

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk368 :
    scan (bucketHit table4) (downCost.drop 28) 2 32434681 15362623 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk369 :
    scan (bucketHit table4) (downCost.drop 27) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (13226164 :: downCost.drop 28) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 13226164 (downCost.drop 28) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk367 checkDown4chunk368

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk370 :
    scan (bucketHit table4) (downCost.drop 27) 2 32499394 15297910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk371 :
    scan (bucketHit table4) (downCost.drop 26) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (13161451 :: downCost.drop 27) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 13161451 (downCost.drop 27) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk369 checkDown4chunk370

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk372 :
    scan (bucketHit table4) (downCost.drop 26) 2 32534771 15262533 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk373 :
    scan (bucketHit table4) (downCost.drop 25) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (13126074 :: downCost.drop 26) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 13126074 (downCost.drop 26) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk371 checkDown4chunk372

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk374 :
    scan (bucketHit table4) (downCost.drop 25) 2 32611974 15185330 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk375 :
    scan (bucketHit table4) (downCost.drop 24) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (13048871 :: downCost.drop 25) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 13048871 (downCost.drop 25) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk373 checkDown4chunk374

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk376 :
    scan (bucketHit table4) (downCost.drop 24) 2 32653968 15143336 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk377 :
    scan (bucketHit table4) (downCost.drop 23) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (13006877 :: downCost.drop 24) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 13006877 (downCost.drop 24) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk375 checkDown4chunk376

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk378 :
    scan (bucketHit table4) (downCost.drop 23) 2 32745173 15052131 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk379 :
    scan (bucketHit table4) (downCost.drop 22) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (12915672 :: downCost.drop 23) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 12915672 (downCost.drop 23) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk377 checkDown4chunk378

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk380 :
    scan (bucketHit table4) (downCost.drop 22) 2 33149745 14647559 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk381 :
    scan (bucketHit table4) (downCost.drop 21) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (12511100 :: downCost.drop 22) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 12511100 (downCost.drop 22) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk379 checkDown4chunk380

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk382 :
    scan (bucketHit table4) (downCost.drop 21) 2 33292892 14504412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk383 :
    scan (bucketHit table4) (downCost.drop 20) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (12367953 :: downCost.drop 21) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 12367953 (downCost.drop 21) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk381 checkDown4chunk382

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk384 :
    scan (bucketHit table4) (downCost.drop 20) 2 33533623 14263681 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk385 :
    scan (bucketHit table4) (downCost.drop 19) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (12127222 :: downCost.drop 20) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 12127222 (downCost.drop 20) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk383 checkDown4chunk384

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk386 :
    scan (bucketHit table4) (downCost.drop 19) 2 33621230 14176074 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk387 :
    scan (bucketHit table4) (downCost.drop 18) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (12039615 :: downCost.drop 19) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 12039615 (downCost.drop 19) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk385 checkDown4chunk386

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk388 :
    scan (bucketHit table4) (downCost.drop 18) 2 34119494 13677810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk389 :
    scan (bucketHit table4) (downCost.drop 17) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (11541351 :: downCost.drop 18) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 11541351 (downCost.drop 18) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk387 checkDown4chunk388

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk390 :
    scan (bucketHit table4) (downCost.drop 17) 2 34231999 13565305 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk391 :
    scan (bucketHit table4) (downCost.drop 16) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (11428846 :: downCost.drop 17) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 11428846 (downCost.drop 17) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk389 checkDown4chunk390

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk392 :
    scan (bucketHit table4) (downCost.drop 16) 2 34597364 13199940 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk393 :
    scan (bucketHit table4) (downCost.drop 15) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (11063481 :: downCost.drop 16) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 11063481 (downCost.drop 16) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk391 checkDown4chunk392

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk394 :
    scan (bucketHit table4) (downCost.drop 15) 2 35007108 12790196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk395 :
    scan (bucketHit table4) (downCost.drop 14) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (10653737 :: downCost.drop 15) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 10653737 (downCost.drop 15) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk393 checkDown4chunk394

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk396 :
    scan (bucketHit table4) (downCost.drop 14) 2 35306627 12490677 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk397 :
    scan (bucketHit table4) (downCost.drop 13) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (10354218 :: downCost.drop 14) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 10354218 (downCost.drop 14) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk395 checkDown4chunk396

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk398 :
    scan (bucketHit table4) (downCost.drop 13) 2 35798080 11999224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk399 :
    scan (bucketHit table4) (downCost.drop 12) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (9862765 :: downCost.drop 13) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 9862765 (downCost.drop 13) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk397 checkDown4chunk398

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk400 :
    scan (bucketHit table4) (downCost.drop 12) 2 36343416 11453888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk401 :
    scan (bucketHit table4) (downCost.drop 11) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (9317429 :: downCost.drop 12) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 9317429 (downCost.drop 12) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk399 checkDown4chunk400

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk402 :
    scan (bucketHit table4) (downCost.drop 11) 2 36537822 11259482 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk403 :
    scan (bucketHit table4) (downCost.drop 10) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (9123023 :: downCost.drop 11) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 9123023 (downCost.drop 11) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk401 checkDown4chunk402

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk404 :
    scan (bucketHit table4) (downCost.drop 10) 2 37611073 10186231 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk405 :
    scan (bucketHit table4) (downCost.drop 9) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (8049772 :: downCost.drop 10) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 8049772 (downCost.drop 10) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk403 checkDown4chunk404

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk406 :
    scan (bucketHit table4) (downCost.drop 9) 2 37847009 9950295 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk407 :
    scan (bucketHit table4) (downCost.drop 8) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (7813836 :: downCost.drop 9) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 7813836 (downCost.drop 9) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk405 checkDown4chunk406

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk408 :
    scan (bucketHit table4) (downCost.drop 8) 2 38341386 9455918 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk409 :
    scan (bucketHit table4) (downCost.drop 7) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk407 checkDown4chunk408

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk410 :
    scan (bucketHit table4) (downCost.drop 8) 2 38600139 9197165 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk411 :
    scan (bucketHit table4) (downCost.drop 8) 1 31280680 16516624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk412 :
    scan (bucketHit table4) (downCost.drop 7) 2 38600139 9197165 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 38600139 9197165 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 38600139 9197165
    (by decide) (by decide) checkDown4chunk410 checkDown4chunk411

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk413 :
    scan (bucketHit table4) (downCost.drop 6) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk409 checkDown4chunk412

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk414 :
    scan (bucketHit table4) (downCost.drop 8) 2 40324640 7472664 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk415 :
    scan (bucketHit table4) (downCost.drop 8) 1 33005181 14792123 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk416 :
    scan (bucketHit table4) (downCost.drop 7) 2 40324640 7472664 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 40324640 7472664 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 40324640 7472664
    (by decide) (by decide) checkDown4chunk414 checkDown4chunk415

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk417 :
    scan (bucketHit table4) (downCost.drop 7) 1 33263934 14533370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk418 :
    scan (bucketHit table4) (downCost.drop 6) 2 40324640 7472664 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 2 40324640 7472664 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 2 40324640 7472664
    (by decide) (by decide) checkDown4chunk416 checkDown4chunk417

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk419 :
    scan (bucketHit table4) (downCost.drop 5) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (5336205 :: downCost.drop 6) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 5336205 (downCost.drop 6) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk413 checkDown4chunk418

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk420 :
    scan (bucketHit table4) (downCost.drop 8) 2 42369865 5427439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk421 :
    scan (bucketHit table4) (downCost.drop 8) 1 35050406 12746898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk422 :
    scan (bucketHit table4) (downCost.drop 7) 2 42369865 5427439 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 42369865 5427439 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 42369865 5427439
    (by decide) (by decide) checkDown4chunk420 checkDown4chunk421

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk423 :
    scan (bucketHit table4) (downCost.drop 7) 1 35309159 12488145 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk424 :
    scan (bucketHit table4) (downCost.drop 6) 2 42369865 5427439 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 2 42369865 5427439 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 2 42369865 5427439
    (by decide) (by decide) checkDown4chunk422 checkDown4chunk423

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk425 :
    scan (bucketHit table4) (downCost.drop 6) 1 37033660 10763644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk426 :
    scan (bucketHit table4) (downCost.drop 5) 2 42369865 5427439 = false := by
  change scan (bucketHit table4) (5336205 :: downCost.drop 6) 2 42369865 5427439 = false
  exact scan_reassemble (bucketHit table4) 5336205 (downCost.drop 6) 2 42369865 5427439
    (by decide) (by decide) checkDown4chunk424 checkDown4chunk425

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk427 :
    scan (bucketHit table4) (downCost.drop 4) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (3290980 :: downCost.drop 5) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 3290980 (downCost.drop 5) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk419 checkDown4chunk426

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk428 :
    scan (bucketHit table4) (downCost.drop 8) 2 43129300 4668004 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk429 :
    scan (bucketHit table4) (downCost.drop 8) 1 35809841 11987463 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk430 :
    scan (bucketHit table4) (downCost.drop 7) 2 43129300 4668004 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 43129300 4668004 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 43129300 4668004
    (by decide) (by decide) checkDown4chunk428 checkDown4chunk429

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk431 :
    scan (bucketHit table4) (downCost.drop 7) 1 36068594 11728710 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk432 :
    scan (bucketHit table4) (downCost.drop 6) 2 43129300 4668004 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 2 43129300 4668004 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 2 43129300 4668004
    (by decide) (by decide) checkDown4chunk430 checkDown4chunk431

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk433 :
    scan (bucketHit table4) (downCost.drop 6) 1 37793095 10004209 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk434 :
    scan (bucketHit table4) (downCost.drop 5) 2 43129300 4668004 = false := by
  change scan (bucketHit table4) (5336205 :: downCost.drop 6) 2 43129300 4668004 = false
  exact scan_reassemble (bucketHit table4) 5336205 (downCost.drop 6) 2 43129300 4668004
    (by decide) (by decide) checkDown4chunk432 checkDown4chunk433

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk435 :
    scan (bucketHit table4) (downCost.drop 5) 1 39838320 7958984 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk436 :
    scan (bucketHit table4) (downCost.drop 4) 2 43129300 4668004 = false := by
  change scan (bucketHit table4) (3290980 :: downCost.drop 5) 2 43129300 4668004 = false
  exact scan_reassemble (bucketHit table4) 3290980 (downCost.drop 5) 2 43129300 4668004
    (by decide) (by decide) checkDown4chunk434 checkDown4chunk435

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk437 :
    scan (bucketHit table4) (downCost.drop 3) 3 45660845 2136459 = false := by
  change scan (bucketHit table4) (2531545 :: downCost.drop 4) 3 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 2531545 (downCost.drop 4) 3 45660845 2136459
    (by decide) (by decide) checkDown4chunk427 checkDown4chunk436

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk438 :
    scan (bucketHit table4) (downCost.drop 2) 4 47797304 0 = false := by
  change scan (bucketHit table4) (2136459 :: downCost.drop 3) 4 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 2136459 (downCost.drop 3) 4 47797304 0
    (by decide) (by decide) checkDown4chunk358 checkDown4chunk437

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk439 :
    scan (bucketHit table4) (downCost.drop 32) 3 46482666 1314638 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk440 :
    scan (bucketHit table4) (downCost.drop 32) 2 33005956 14791348 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk441 :
    scan (bucketHit table4) (downCost.drop 31) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (13476710 :: downCost.drop 32) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 13476710 (downCost.drop 32) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk439 checkDown4chunk440

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk442 :
    scan (bucketHit table4) (downCost.drop 31) 2 33049922 14747382 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk443 :
    scan (bucketHit table4) (downCost.drop 30) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (13432744 :: downCost.drop 31) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 13432744 (downCost.drop 31) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk441 checkDown4chunk442

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk444 :
    scan (bucketHit table4) (downCost.drop 30) 2 33085373 14711931 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk445 :
    scan (bucketHit table4) (downCost.drop 29) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (13397293 :: downCost.drop 30) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 13397293 (downCost.drop 30) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk443 checkDown4chunk444

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk446 :
    scan (bucketHit table4) (downCost.drop 29) 2 33149056 14648248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk447 :
    scan (bucketHit table4) (downCost.drop 28) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (13333610 :: downCost.drop 29) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 13333610 (downCost.drop 29) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk445 checkDown4chunk446

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk448 :
    scan (bucketHit table4) (downCost.drop 28) 2 33256502 14540802 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk449 :
    scan (bucketHit table4) (downCost.drop 27) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (13226164 :: downCost.drop 28) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 13226164 (downCost.drop 28) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk447 checkDown4chunk448

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk450 :
    scan (bucketHit table4) (downCost.drop 27) 2 33321215 14476089 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk451 :
    scan (bucketHit table4) (downCost.drop 26) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (13161451 :: downCost.drop 27) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 13161451 (downCost.drop 27) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk449 checkDown4chunk450

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk452 :
    scan (bucketHit table4) (downCost.drop 26) 2 33356592 14440712 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk453 :
    scan (bucketHit table4) (downCost.drop 25) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (13126074 :: downCost.drop 26) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 13126074 (downCost.drop 26) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk451 checkDown4chunk452

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk454 :
    scan (bucketHit table4) (downCost.drop 25) 2 33433795 14363509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk455 :
    scan (bucketHit table4) (downCost.drop 24) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (13048871 :: downCost.drop 25) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 13048871 (downCost.drop 25) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk453 checkDown4chunk454

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk456 :
    scan (bucketHit table4) (downCost.drop 24) 2 33475789 14321515 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk457 :
    scan (bucketHit table4) (downCost.drop 23) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (13006877 :: downCost.drop 24) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 13006877 (downCost.drop 24) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk455 checkDown4chunk456

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk458 :
    scan (bucketHit table4) (downCost.drop 23) 2 33566994 14230310 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk459 :
    scan (bucketHit table4) (downCost.drop 22) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (12915672 :: downCost.drop 23) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 12915672 (downCost.drop 23) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk457 checkDown4chunk458

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk460 :
    scan (bucketHit table4) (downCost.drop 22) 2 33971566 13825738 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk461 :
    scan (bucketHit table4) (downCost.drop 21) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (12511100 :: downCost.drop 22) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 12511100 (downCost.drop 22) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk459 checkDown4chunk460

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk462 :
    scan (bucketHit table4) (downCost.drop 21) 2 34114713 13682591 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk463 :
    scan (bucketHit table4) (downCost.drop 20) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (12367953 :: downCost.drop 21) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 12367953 (downCost.drop 21) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk461 checkDown4chunk462

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk464 :
    scan (bucketHit table4) (downCost.drop 20) 2 34355444 13441860 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk465 :
    scan (bucketHit table4) (downCost.drop 19) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (12127222 :: downCost.drop 20) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 12127222 (downCost.drop 20) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk463 checkDown4chunk464

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk466 :
    scan (bucketHit table4) (downCost.drop 19) 2 34443051 13354253 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk467 :
    scan (bucketHit table4) (downCost.drop 18) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (12039615 :: downCost.drop 19) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 12039615 (downCost.drop 19) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk465 checkDown4chunk466

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk468 :
    scan (bucketHit table4) (downCost.drop 18) 2 34941315 12855989 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk469 :
    scan (bucketHit table4) (downCost.drop 17) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (11541351 :: downCost.drop 18) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 11541351 (downCost.drop 18) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk467 checkDown4chunk468

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk470 :
    scan (bucketHit table4) (downCost.drop 17) 2 35053820 12743484 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk471 :
    scan (bucketHit table4) (downCost.drop 16) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (11428846 :: downCost.drop 17) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 11428846 (downCost.drop 17) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk469 checkDown4chunk470

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk472 :
    scan (bucketHit table4) (downCost.drop 16) 2 35419185 12378119 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk473 :
    scan (bucketHit table4) (downCost.drop 15) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (11063481 :: downCost.drop 16) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 11063481 (downCost.drop 16) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk471 checkDown4chunk472

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk474 :
    scan (bucketHit table4) (downCost.drop 15) 2 35828929 11968375 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk475 :
    scan (bucketHit table4) (downCost.drop 14) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (10653737 :: downCost.drop 15) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 10653737 (downCost.drop 15) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk473 checkDown4chunk474

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk476 :
    scan (bucketHit table4) (downCost.drop 14) 2 36128448 11668856 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk477 :
    scan (bucketHit table4) (downCost.drop 13) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (10354218 :: downCost.drop 14) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 10354218 (downCost.drop 14) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk475 checkDown4chunk476

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk478 :
    scan (bucketHit table4) (downCost.drop 13) 2 36619901 11177403 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk479 :
    scan (bucketHit table4) (downCost.drop 12) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (9862765 :: downCost.drop 13) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 9862765 (downCost.drop 13) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk477 checkDown4chunk478

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk480 :
    scan (bucketHit table4) (downCost.drop 12) 2 37165237 10632067 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk481 :
    scan (bucketHit table4) (downCost.drop 11) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (9317429 :: downCost.drop 12) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 9317429 (downCost.drop 12) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk479 checkDown4chunk480

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk482 :
    scan (bucketHit table4) (downCost.drop 11) 2 37359643 10437661 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk483 :
    scan (bucketHit table4) (downCost.drop 10) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (9123023 :: downCost.drop 11) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 9123023 (downCost.drop 11) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk481 checkDown4chunk482

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk484 :
    scan (bucketHit table4) (downCost.drop 10) 2 38432894 9364410 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk485 :
    scan (bucketHit table4) (downCost.drop 9) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (8049772 :: downCost.drop 10) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 8049772 (downCost.drop 10) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk483 checkDown4chunk484

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk486 :
    scan (bucketHit table4) (downCost.drop 9) 2 38668830 9128474 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk487 :
    scan (bucketHit table4) (downCost.drop 8) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (7813836 :: downCost.drop 9) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 7813836 (downCost.drop 9) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk485 checkDown4chunk486

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk488 :
    scan (bucketHit table4) (downCost.drop 8) 2 39163207 8634097 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk489 :
    scan (bucketHit table4) (downCost.drop 7) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk487 checkDown4chunk488

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk490 :
    scan (bucketHit table4) (downCost.drop 8) 2 39421960 8375344 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk491 :
    scan (bucketHit table4) (downCost.drop 8) 1 32102501 15694803 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk492 :
    scan (bucketHit table4) (downCost.drop 7) 2 39421960 8375344 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 39421960 8375344 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 39421960 8375344
    (by decide) (by decide) checkDown4chunk490 checkDown4chunk491

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk493 :
    scan (bucketHit table4) (downCost.drop 6) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk489 checkDown4chunk492

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk494 :
    scan (bucketHit table4) (downCost.drop 8) 2 41146461 6650843 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk495 :
    scan (bucketHit table4) (downCost.drop 8) 1 33827002 13970302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk496 :
    scan (bucketHit table4) (downCost.drop 7) 2 41146461 6650843 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 41146461 6650843 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 41146461 6650843
    (by decide) (by decide) checkDown4chunk494 checkDown4chunk495

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk497 :
    scan (bucketHit table4) (downCost.drop 7) 1 34085755 13711549 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk498 :
    scan (bucketHit table4) (downCost.drop 6) 2 41146461 6650843 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 2 41146461 6650843 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 2 41146461 6650843
    (by decide) (by decide) checkDown4chunk496 checkDown4chunk497

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk499 :
    scan (bucketHit table4) (downCost.drop 5) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (5336205 :: downCost.drop 6) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 5336205 (downCost.drop 6) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk493 checkDown4chunk498

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk500 :
    scan (bucketHit table4) (downCost.drop 8) 2 43191686 4605618 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk501 :
    scan (bucketHit table4) (downCost.drop 8) 1 35872227 11925077 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk502 :
    scan (bucketHit table4) (downCost.drop 7) 2 43191686 4605618 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 43191686 4605618 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 43191686 4605618
    (by decide) (by decide) checkDown4chunk500 checkDown4chunk501

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk503 :
    scan (bucketHit table4) (downCost.drop 7) 1 36130980 11666324 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk504 :
    scan (bucketHit table4) (downCost.drop 6) 2 43191686 4605618 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 2 43191686 4605618 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 2 43191686 4605618
    (by decide) (by decide) checkDown4chunk502 checkDown4chunk503

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk505 :
    scan (bucketHit table4) (downCost.drop 6) 1 37855481 9941823 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk506 :
    scan (bucketHit table4) (downCost.drop 5) 2 43191686 4605618 = false := by
  change scan (bucketHit table4) (5336205 :: downCost.drop 6) 2 43191686 4605618 = false
  exact scan_reassemble (bucketHit table4) 5336205 (downCost.drop 6) 2 43191686 4605618
    (by decide) (by decide) checkDown4chunk504 checkDown4chunk505

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk507 :
    scan (bucketHit table4) (downCost.drop 4) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (3290980 :: downCost.drop 5) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 3290980 (downCost.drop 5) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk499 checkDown4chunk506

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk508 :
    scan (bucketHit table4) (downCost.drop 8) 2 43951121 3846183 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk509 :
    scan (bucketHit table4) (downCost.drop 8) 1 36631662 11165642 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk510 :
    scan (bucketHit table4) (downCost.drop 7) 2 43951121 3846183 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 43951121 3846183 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 43951121 3846183
    (by decide) (by decide) checkDown4chunk508 checkDown4chunk509

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk511 :
    scan (bucketHit table4) (downCost.drop 7) 1 36890415 10906889 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk512 :
    scan (bucketHit table4) (downCost.drop 6) 2 43951121 3846183 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 2 43951121 3846183 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 2 43951121 3846183
    (by decide) (by decide) checkDown4chunk510 checkDown4chunk511

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk513 :
    scan (bucketHit table4) (downCost.drop 6) 1 38614916 9182388 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk514 :
    scan (bucketHit table4) (downCost.drop 5) 2 43951121 3846183 = false := by
  change scan (bucketHit table4) (5336205 :: downCost.drop 6) 2 43951121 3846183 = false
  exact scan_reassemble (bucketHit table4) 5336205 (downCost.drop 6) 2 43951121 3846183
    (by decide) (by decide) checkDown4chunk512 checkDown4chunk513

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk515 :
    scan (bucketHit table4) (downCost.drop 5) 1 40660141 7137163 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk516 :
    scan (bucketHit table4) (downCost.drop 4) 2 43951121 3846183 = false := by
  change scan (bucketHit table4) (3290980 :: downCost.drop 5) 2 43951121 3846183 = false
  exact scan_reassemble (bucketHit table4) 3290980 (downCost.drop 5) 2 43951121 3846183
    (by decide) (by decide) checkDown4chunk514 checkDown4chunk515

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk517 :
    scan (bucketHit table4) (downCost.drop 3) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (2531545 :: downCost.drop 4) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 2531545 (downCost.drop 4) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk507 checkDown4chunk516

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk518 :
    scan (bucketHit table4) (downCost.drop 8) 2 44346207 3451097 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk519 :
    scan (bucketHit table4) (downCost.drop 8) 1 37026748 10770556 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk520 :
    scan (bucketHit table4) (downCost.drop 7) 2 44346207 3451097 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 44346207 3451097 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 44346207 3451097
    (by decide) (by decide) checkDown4chunk518 checkDown4chunk519

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk521 :
    scan (bucketHit table4) (downCost.drop 7) 1 37285501 10511803 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk522 :
    scan (bucketHit table4) (downCost.drop 6) 2 44346207 3451097 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 2 44346207 3451097 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 2 44346207 3451097
    (by decide) (by decide) checkDown4chunk520 checkDown4chunk521

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk523 :
    scan (bucketHit table4) (downCost.drop 6) 1 39010002 8787302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk524 :
    scan (bucketHit table4) (downCost.drop 5) 2 44346207 3451097 = false := by
  change scan (bucketHit table4) (5336205 :: downCost.drop 6) 2 44346207 3451097 = false
  exact scan_reassemble (bucketHit table4) 5336205 (downCost.drop 6) 2 44346207 3451097
    (by decide) (by decide) checkDown4chunk522 checkDown4chunk523

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk525 :
    scan (bucketHit table4) (downCost.drop 5) 1 41055227 6742077 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk526 :
    scan (bucketHit table4) (downCost.drop 4) 2 44346207 3451097 = false := by
  change scan (bucketHit table4) (3290980 :: downCost.drop 5) 2 44346207 3451097 = false
  exact scan_reassemble (bucketHit table4) 3290980 (downCost.drop 5) 2 44346207 3451097
    (by decide) (by decide) checkDown4chunk524 checkDown4chunk525

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk527 :
    scan (bucketHit table4) (downCost.drop 4) 1 41814662 5982642 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk528 :
    scan (bucketHit table4) (downCost.drop 3) 2 44346207 3451097 = false := by
  change scan (bucketHit table4) (2531545 :: downCost.drop 4) 2 44346207 3451097 = false
  exact scan_reassemble (bucketHit table4) 2531545 (downCost.drop 4) 2 44346207 3451097
    (by decide) (by decide) checkDown4chunk526 checkDown4chunk527

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk529 :
    scan (bucketHit table4) (downCost.drop 2) 3 46482666 1314638 = false := by
  change scan (bucketHit table4) (2136459 :: downCost.drop 3) 3 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 2136459 (downCost.drop 3) 3 46482666 1314638
    (by decide) (by decide) checkDown4chunk517 checkDown4chunk528

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk530 :
    scan (bucketHit table4) (downCost.drop 1) 4 47797304 0 = false := by
  change scan (bucketHit table4) (1314638 :: downCost.drop 2) 4 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 1314638 (downCost.drop 2) 4 47797304 0
    (by decide) (by decide) checkDown4chunk438 checkDown4chunk529

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk531 :
    scan (bucketHit table4) (downCost.drop 32) 3 47797304 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk532 :
    scan (bucketHit table4) (downCost.drop 32) 2 34320594 13476710 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk533 :
    scan (bucketHit table4) (downCost.drop 31) 3 47797304 0 = false := by
  change scan (bucketHit table4) (13476710 :: downCost.drop 32) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 13476710 (downCost.drop 32) 3 47797304 0
    (by decide) (by decide) checkDown4chunk531 checkDown4chunk532

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk534 :
    scan (bucketHit table4) (downCost.drop 31) 2 34364560 13432744 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk535 :
    scan (bucketHit table4) (downCost.drop 30) 3 47797304 0 = false := by
  change scan (bucketHit table4) (13432744 :: downCost.drop 31) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 13432744 (downCost.drop 31) 3 47797304 0
    (by decide) (by decide) checkDown4chunk533 checkDown4chunk534

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk536 :
    scan (bucketHit table4) (downCost.drop 30) 2 34400011 13397293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk537 :
    scan (bucketHit table4) (downCost.drop 29) 3 47797304 0 = false := by
  change scan (bucketHit table4) (13397293 :: downCost.drop 30) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 13397293 (downCost.drop 30) 3 47797304 0
    (by decide) (by decide) checkDown4chunk535 checkDown4chunk536

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk538 :
    scan (bucketHit table4) (downCost.drop 29) 2 34463694 13333610 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk539 :
    scan (bucketHit table4) (downCost.drop 28) 3 47797304 0 = false := by
  change scan (bucketHit table4) (13333610 :: downCost.drop 29) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 13333610 (downCost.drop 29) 3 47797304 0
    (by decide) (by decide) checkDown4chunk537 checkDown4chunk538

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk540 :
    scan (bucketHit table4) (downCost.drop 28) 2 34571140 13226164 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk541 :
    scan (bucketHit table4) (downCost.drop 27) 3 47797304 0 = false := by
  change scan (bucketHit table4) (13226164 :: downCost.drop 28) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 13226164 (downCost.drop 28) 3 47797304 0
    (by decide) (by decide) checkDown4chunk539 checkDown4chunk540

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk542 :
    scan (bucketHit table4) (downCost.drop 27) 2 34635853 13161451 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk543 :
    scan (bucketHit table4) (downCost.drop 26) 3 47797304 0 = false := by
  change scan (bucketHit table4) (13161451 :: downCost.drop 27) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 13161451 (downCost.drop 27) 3 47797304 0
    (by decide) (by decide) checkDown4chunk541 checkDown4chunk542

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk544 :
    scan (bucketHit table4) (downCost.drop 26) 2 34671230 13126074 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk545 :
    scan (bucketHit table4) (downCost.drop 25) 3 47797304 0 = false := by
  change scan (bucketHit table4) (13126074 :: downCost.drop 26) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 13126074 (downCost.drop 26) 3 47797304 0
    (by decide) (by decide) checkDown4chunk543 checkDown4chunk544

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk546 :
    scan (bucketHit table4) (downCost.drop 25) 2 34748433 13048871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk547 :
    scan (bucketHit table4) (downCost.drop 24) 3 47797304 0 = false := by
  change scan (bucketHit table4) (13048871 :: downCost.drop 25) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 13048871 (downCost.drop 25) 3 47797304 0
    (by decide) (by decide) checkDown4chunk545 checkDown4chunk546

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk548 :
    scan (bucketHit table4) (downCost.drop 24) 2 34790427 13006877 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk549 :
    scan (bucketHit table4) (downCost.drop 23) 3 47797304 0 = false := by
  change scan (bucketHit table4) (13006877 :: downCost.drop 24) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 13006877 (downCost.drop 24) 3 47797304 0
    (by decide) (by decide) checkDown4chunk547 checkDown4chunk548

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk550 :
    scan (bucketHit table4) (downCost.drop 23) 2 34881632 12915672 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk551 :
    scan (bucketHit table4) (downCost.drop 22) 3 47797304 0 = false := by
  change scan (bucketHit table4) (12915672 :: downCost.drop 23) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 12915672 (downCost.drop 23) 3 47797304 0
    (by decide) (by decide) checkDown4chunk549 checkDown4chunk550

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk552 :
    scan (bucketHit table4) (downCost.drop 22) 2 35286204 12511100 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk553 :
    scan (bucketHit table4) (downCost.drop 21) 3 47797304 0 = false := by
  change scan (bucketHit table4) (12511100 :: downCost.drop 22) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 12511100 (downCost.drop 22) 3 47797304 0
    (by decide) (by decide) checkDown4chunk551 checkDown4chunk552

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk554 :
    scan (bucketHit table4) (downCost.drop 21) 2 35429351 12367953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk555 :
    scan (bucketHit table4) (downCost.drop 20) 3 47797304 0 = false := by
  change scan (bucketHit table4) (12367953 :: downCost.drop 21) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 12367953 (downCost.drop 21) 3 47797304 0
    (by decide) (by decide) checkDown4chunk553 checkDown4chunk554

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk556 :
    scan (bucketHit table4) (downCost.drop 20) 2 35670082 12127222 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk557 :
    scan (bucketHit table4) (downCost.drop 19) 3 47797304 0 = false := by
  change scan (bucketHit table4) (12127222 :: downCost.drop 20) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 12127222 (downCost.drop 20) 3 47797304 0
    (by decide) (by decide) checkDown4chunk555 checkDown4chunk556

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk558 :
    scan (bucketHit table4) (downCost.drop 19) 2 35757689 12039615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk559 :
    scan (bucketHit table4) (downCost.drop 18) 3 47797304 0 = false := by
  change scan (bucketHit table4) (12039615 :: downCost.drop 19) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 12039615 (downCost.drop 19) 3 47797304 0
    (by decide) (by decide) checkDown4chunk557 checkDown4chunk558

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk560 :
    scan (bucketHit table4) (downCost.drop 18) 2 36255953 11541351 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk561 :
    scan (bucketHit table4) (downCost.drop 17) 3 47797304 0 = false := by
  change scan (bucketHit table4) (11541351 :: downCost.drop 18) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 11541351 (downCost.drop 18) 3 47797304 0
    (by decide) (by decide) checkDown4chunk559 checkDown4chunk560

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk562 :
    scan (bucketHit table4) (downCost.drop 17) 2 36368458 11428846 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk563 :
    scan (bucketHit table4) (downCost.drop 16) 3 47797304 0 = false := by
  change scan (bucketHit table4) (11428846 :: downCost.drop 17) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 11428846 (downCost.drop 17) 3 47797304 0
    (by decide) (by decide) checkDown4chunk561 checkDown4chunk562

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk564 :
    scan (bucketHit table4) (downCost.drop 16) 2 36733823 11063481 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk565 :
    scan (bucketHit table4) (downCost.drop 15) 3 47797304 0 = false := by
  change scan (bucketHit table4) (11063481 :: downCost.drop 16) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 11063481 (downCost.drop 16) 3 47797304 0
    (by decide) (by decide) checkDown4chunk563 checkDown4chunk564

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk566 :
    scan (bucketHit table4) (downCost.drop 15) 2 37143567 10653737 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk567 :
    scan (bucketHit table4) (downCost.drop 14) 3 47797304 0 = false := by
  change scan (bucketHit table4) (10653737 :: downCost.drop 15) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 10653737 (downCost.drop 15) 3 47797304 0
    (by decide) (by decide) checkDown4chunk565 checkDown4chunk566

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk568 :
    scan (bucketHit table4) (downCost.drop 14) 2 37443086 10354218 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk569 :
    scan (bucketHit table4) (downCost.drop 13) 3 47797304 0 = false := by
  change scan (bucketHit table4) (10354218 :: downCost.drop 14) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 10354218 (downCost.drop 14) 3 47797304 0
    (by decide) (by decide) checkDown4chunk567 checkDown4chunk568

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk570 :
    scan (bucketHit table4) (downCost.drop 13) 2 37934539 9862765 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk571 :
    scan (bucketHit table4) (downCost.drop 12) 3 47797304 0 = false := by
  change scan (bucketHit table4) (9862765 :: downCost.drop 13) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 9862765 (downCost.drop 13) 3 47797304 0
    (by decide) (by decide) checkDown4chunk569 checkDown4chunk570

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk572 :
    scan (bucketHit table4) (downCost.drop 12) 2 38479875 9317429 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk573 :
    scan (bucketHit table4) (downCost.drop 11) 3 47797304 0 = false := by
  change scan (bucketHit table4) (9317429 :: downCost.drop 12) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 9317429 (downCost.drop 12) 3 47797304 0
    (by decide) (by decide) checkDown4chunk571 checkDown4chunk572

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk574 :
    scan (bucketHit table4) (downCost.drop 11) 2 38674281 9123023 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk575 :
    scan (bucketHit table4) (downCost.drop 10) 3 47797304 0 = false := by
  change scan (bucketHit table4) (9123023 :: downCost.drop 11) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 9123023 (downCost.drop 11) 3 47797304 0
    (by decide) (by decide) checkDown4chunk573 checkDown4chunk574

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk576 :
    scan (bucketHit table4) (downCost.drop 10) 2 39747532 8049772 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk577 :
    scan (bucketHit table4) (downCost.drop 9) 3 47797304 0 = false := by
  change scan (bucketHit table4) (8049772 :: downCost.drop 10) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 8049772 (downCost.drop 10) 3 47797304 0
    (by decide) (by decide) checkDown4chunk575 checkDown4chunk576

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk578 :
    scan (bucketHit table4) (downCost.drop 9) 2 39983468 7813836 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk579 :
    scan (bucketHit table4) (downCost.drop 8) 3 47797304 0 = false := by
  change scan (bucketHit table4) (7813836 :: downCost.drop 9) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 7813836 (downCost.drop 9) 3 47797304 0
    (by decide) (by decide) checkDown4chunk577 checkDown4chunk578

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk580 :
    scan (bucketHit table4) (downCost.drop 8) 2 40477845 7319459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk581 :
    scan (bucketHit table4) (downCost.drop 7) 3 47797304 0 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 3 47797304 0
    (by decide) (by decide) checkDown4chunk579 checkDown4chunk580

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk582 :
    scan (bucketHit table4) (downCost.drop 8) 2 40736598 7060706 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk583 :
    scan (bucketHit table4) (downCost.drop 8) 1 33417139 14380165 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk584 :
    scan (bucketHit table4) (downCost.drop 7) 2 40736598 7060706 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 40736598 7060706 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 40736598 7060706
    (by decide) (by decide) checkDown4chunk582 checkDown4chunk583

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk585 :
    scan (bucketHit table4) (downCost.drop 6) 3 47797304 0 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 3 47797304 0
    (by decide) (by decide) checkDown4chunk581 checkDown4chunk584

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk586 :
    scan (bucketHit table4) (downCost.drop 8) 2 42461099 5336205 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk587 :
    scan (bucketHit table4) (downCost.drop 8) 1 35141640 12655664 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk588 :
    scan (bucketHit table4) (downCost.drop 7) 2 42461099 5336205 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 42461099 5336205
    (by decide) (by decide) checkDown4chunk586 checkDown4chunk587

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk589 :
    scan (bucketHit table4) (downCost.drop 7) 1 35400393 12396911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk590 :
    scan (bucketHit table4) (downCost.drop 6) 2 42461099 5336205 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 2 42461099 5336205 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 2 42461099 5336205
    (by decide) (by decide) checkDown4chunk588 checkDown4chunk589

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk591 :
    scan (bucketHit table4) (downCost.drop 5) 3 47797304 0 = false := by
  change scan (bucketHit table4) (5336205 :: downCost.drop 6) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 5336205 (downCost.drop 6) 3 47797304 0
    (by decide) (by decide) checkDown4chunk585 checkDown4chunk590

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk592 :
    scan (bucketHit table4) (downCost.drop 8) 2 44506324 3290980 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk593 :
    scan (bucketHit table4) (downCost.drop 8) 1 37186865 10610439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk594 :
    scan (bucketHit table4) (downCost.drop 7) 2 44506324 3290980 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 44506324 3290980
    (by decide) (by decide) checkDown4chunk592 checkDown4chunk593

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk595 :
    scan (bucketHit table4) (downCost.drop 7) 1 37445618 10351686 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk596 :
    scan (bucketHit table4) (downCost.drop 6) 2 44506324 3290980 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 2 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 2 44506324 3290980
    (by decide) (by decide) checkDown4chunk594 checkDown4chunk595

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk597 :
    scan (bucketHit table4) (downCost.drop 6) 1 39170119 8627185 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk598 :
    scan (bucketHit table4) (downCost.drop 5) 2 44506324 3290980 = false := by
  change scan (bucketHit table4) (5336205 :: downCost.drop 6) 2 44506324 3290980 = false
  exact scan_reassemble (bucketHit table4) 5336205 (downCost.drop 6) 2 44506324 3290980
    (by decide) (by decide) checkDown4chunk596 checkDown4chunk597

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk599 :
    scan (bucketHit table4) (downCost.drop 4) 3 47797304 0 = false := by
  change scan (bucketHit table4) (3290980 :: downCost.drop 5) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 3290980 (downCost.drop 5) 3 47797304 0
    (by decide) (by decide) checkDown4chunk591 checkDown4chunk598

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk600 :
    scan (bucketHit table4) (downCost.drop 8) 2 45265759 2531545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk601 :
    scan (bucketHit table4) (downCost.drop 8) 1 37946300 9851004 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk602 :
    scan (bucketHit table4) (downCost.drop 7) 2 45265759 2531545 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 45265759 2531545
    (by decide) (by decide) checkDown4chunk600 checkDown4chunk601

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk603 :
    scan (bucketHit table4) (downCost.drop 7) 1 38205053 9592251 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk604 :
    scan (bucketHit table4) (downCost.drop 6) 2 45265759 2531545 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 2 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 2 45265759 2531545
    (by decide) (by decide) checkDown4chunk602 checkDown4chunk603

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk605 :
    scan (bucketHit table4) (downCost.drop 6) 1 39929554 7867750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk606 :
    scan (bucketHit table4) (downCost.drop 5) 2 45265759 2531545 = false := by
  change scan (bucketHit table4) (5336205 :: downCost.drop 6) 2 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 5336205 (downCost.drop 6) 2 45265759 2531545
    (by decide) (by decide) checkDown4chunk604 checkDown4chunk605

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk607 :
    scan (bucketHit table4) (downCost.drop 5) 1 41974779 5822525 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk608 :
    scan (bucketHit table4) (downCost.drop 4) 2 45265759 2531545 = false := by
  change scan (bucketHit table4) (3290980 :: downCost.drop 5) 2 45265759 2531545 = false
  exact scan_reassemble (bucketHit table4) 3290980 (downCost.drop 5) 2 45265759 2531545
    (by decide) (by decide) checkDown4chunk606 checkDown4chunk607

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk609 :
    scan (bucketHit table4) (downCost.drop 3) 3 47797304 0 = false := by
  change scan (bucketHit table4) (2531545 :: downCost.drop 4) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 2531545 (downCost.drop 4) 3 47797304 0
    (by decide) (by decide) checkDown4chunk599 checkDown4chunk608

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk610 :
    scan (bucketHit table4) (downCost.drop 8) 2 45660845 2136459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk611 :
    scan (bucketHit table4) (downCost.drop 8) 1 38341386 9455918 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk612 :
    scan (bucketHit table4) (downCost.drop 7) 2 45660845 2136459 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 45660845 2136459
    (by decide) (by decide) checkDown4chunk610 checkDown4chunk611

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk613 :
    scan (bucketHit table4) (downCost.drop 7) 1 38600139 9197165 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk614 :
    scan (bucketHit table4) (downCost.drop 6) 2 45660845 2136459 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 2 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 2 45660845 2136459
    (by decide) (by decide) checkDown4chunk612 checkDown4chunk613

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk615 :
    scan (bucketHit table4) (downCost.drop 6) 1 40324640 7472664 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk616 :
    scan (bucketHit table4) (downCost.drop 5) 2 45660845 2136459 = false := by
  change scan (bucketHit table4) (5336205 :: downCost.drop 6) 2 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 5336205 (downCost.drop 6) 2 45660845 2136459
    (by decide) (by decide) checkDown4chunk614 checkDown4chunk615

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk617 :
    scan (bucketHit table4) (downCost.drop 5) 1 42369865 5427439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk618 :
    scan (bucketHit table4) (downCost.drop 4) 2 45660845 2136459 = false := by
  change scan (bucketHit table4) (3290980 :: downCost.drop 5) 2 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 3290980 (downCost.drop 5) 2 45660845 2136459
    (by decide) (by decide) checkDown4chunk616 checkDown4chunk617

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk619 :
    scan (bucketHit table4) (downCost.drop 4) 1 43129300 4668004 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk620 :
    scan (bucketHit table4) (downCost.drop 3) 2 45660845 2136459 = false := by
  change scan (bucketHit table4) (2531545 :: downCost.drop 4) 2 45660845 2136459 = false
  exact scan_reassemble (bucketHit table4) 2531545 (downCost.drop 4) 2 45660845 2136459
    (by decide) (by decide) checkDown4chunk618 checkDown4chunk619

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk621 :
    scan (bucketHit table4) (downCost.drop 2) 3 47797304 0 = false := by
  change scan (bucketHit table4) (2136459 :: downCost.drop 3) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 2136459 (downCost.drop 3) 3 47797304 0
    (by decide) (by decide) checkDown4chunk609 checkDown4chunk620

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk622 :
    scan (bucketHit table4) (downCost.drop 8) 2 46482666 1314638 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk623 :
    scan (bucketHit table4) (downCost.drop 8) 1 39163207 8634097 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk624 :
    scan (bucketHit table4) (downCost.drop 7) 2 46482666 1314638 = false := by
  change scan (bucketHit table4) (7319459 :: downCost.drop 8) 2 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 7319459 (downCost.drop 8) 2 46482666 1314638
    (by decide) (by decide) checkDown4chunk622 checkDown4chunk623

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk625 :
    scan (bucketHit table4) (downCost.drop 7) 1 39421960 8375344 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk626 :
    scan (bucketHit table4) (downCost.drop 6) 2 46482666 1314638 = false := by
  change scan (bucketHit table4) (7060706 :: downCost.drop 7) 2 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 7060706 (downCost.drop 7) 2 46482666 1314638
    (by decide) (by decide) checkDown4chunk624 checkDown4chunk625

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk627 :
    scan (bucketHit table4) (downCost.drop 6) 1 41146461 6650843 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk628 :
    scan (bucketHit table4) (downCost.drop 5) 2 46482666 1314638 = false := by
  change scan (bucketHit table4) (5336205 :: downCost.drop 6) 2 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 5336205 (downCost.drop 6) 2 46482666 1314638
    (by decide) (by decide) checkDown4chunk626 checkDown4chunk627

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk629 :
    scan (bucketHit table4) (downCost.drop 5) 1 43191686 4605618 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk630 :
    scan (bucketHit table4) (downCost.drop 4) 2 46482666 1314638 = false := by
  change scan (bucketHit table4) (3290980 :: downCost.drop 5) 2 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 3290980 (downCost.drop 5) 2 46482666 1314638
    (by decide) (by decide) checkDown4chunk628 checkDown4chunk629

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk631 :
    scan (bucketHit table4) (downCost.drop 4) 1 43951121 3846183 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk632 :
    scan (bucketHit table4) (downCost.drop 3) 2 46482666 1314638 = false := by
  change scan (bucketHit table4) (2531545 :: downCost.drop 4) 2 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 2531545 (downCost.drop 4) 2 46482666 1314638
    (by decide) (by decide) checkDown4chunk630 checkDown4chunk631

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk633 :
    scan (bucketHit table4) (downCost.drop 3) 1 44346207 3451097 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk634 :
    scan (bucketHit table4) (downCost.drop 2) 2 46482666 1314638 = false := by
  change scan (bucketHit table4) (2136459 :: downCost.drop 3) 2 46482666 1314638 = false
  exact scan_reassemble (bucketHit table4) 2136459 (downCost.drop 3) 2 46482666 1314638
    (by decide) (by decide) checkDown4chunk632 checkDown4chunk633

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4chunk635 :
    scan (bucketHit table4) (downCost.drop 1) 3 47797304 0 = false := by
  change scan (bucketHit table4) (1314638 :: downCost.drop 2) 3 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 1314638 (downCost.drop 2) 3 47797304 0
    (by decide) (by decide) checkDown4chunk621 checkDown4chunk634

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown4 :
    scan (bucketHit table4) (downCost.drop 0) 4 47797304 0 = false := by
  change scan (bucketHit table4) (0 :: downCost.drop 1) 4 47797304 0 = false
  exact scan_reassemble (bucketHit table4) 0 (downCost.drop 1) 4 47797304 0
    (by decide) (by decide) checkDown4chunk530 checkDown4chunk635

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    q ≠ 126065450 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 126065450 62122783 4 5982642 14325479 downCost upCost queries table4 downOrder upOrder qBound
  · exact floor ([0,1314638,2136459,2531545] : List ℕ).toFinset downCost.toFinset 4 2531545 5982642
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([460808,2942989,4581924,6339758] : List ℕ).toFinset upCost.toFinset 4 6339758 14325479
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp4
  · exact checkDown4
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro q hq x y hx hy same part
  exact row4 x y hx hy part (same.symm.trans part) hq
end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := SparseExchangePoints.answer
