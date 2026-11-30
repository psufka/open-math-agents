import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib
import Mathlib.Tactic.Eval

namespace Sparse148Arithmetic
open Finset
open scoped Classical

def sums : List ℕ → ℕ → List ℕ
  | [], 0 => [0]
  | [], _+1 => []
  | _::_, 0 => [0]
  | w::ws,k+1 => sums ws (k+1) ++ (sums ws k).map (·+w)

private def clipped : List ℕ → ℕ → ℕ → ℕ → List ℕ
  | _, 0, lo, hi => if lo=0 ∧ 0<hi then [0] else []
  | [], _+1, _, _ => []
  | w::ws, k+1, lo, hi =>
    clipped ws (k+1) lo hi ++
      (if w<hi then (clipped ws k (lo-w) (hi-w)).map (·+w) else [])

private theorem clipped_iff (ws : List ℕ) (k lo hi q : ℕ) :
    q∈clipped ws k lo hi ↔ lo≤q ∧ q<hi ∧ q∈sums ws k := by
  induction ws generalizing k lo hi q with
  | nil =>
    cases k with
    | zero => by_cases h : lo=0 ∧ 0<hi <;> simp [clipped,sums,h] <;> omega
    | succ k => simp [clipped,sums]
  | cons w ws ih =>
    cases k with
    | zero => by_cases h : lo=0 ∧ 0<hi <;> simp [clipped,sums,h] <;> omega
    | succ k =>
      simp only [clipped,sums,List.mem_append,List.mem_map,ih]
      by_cases valid : w<hi
      · simp only [if_pos valid,List.mem_map,ih]
        constructor
        · rintro (⟨low,up,old⟩ | ⟨v,⟨low,up,found⟩,eq⟩)
          · exact ⟨low,up,Or.inl old⟩
          · exact ⟨by omega,by omega,Or.inr ⟨v,found,eq⟩⟩
        · rintro ⟨low,up,old|⟨v,hit,eq⟩⟩
          · exact Or.inl ⟨low,up,old⟩
          · exact Or.inr ⟨v,⟨by omega,by omega,hit⟩,eq⟩
      · simp only [if_neg valid,List.not_mem_nil,or_false]
        constructor
        · rintro ⟨low,up,old⟩
          exact ⟨low,up,Or.inl old⟩
        · rintro ⟨low,up,old|⟨v,hit,eq⟩⟩
          · exact ⟨low,up,old⟩
          · omega


private def v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240

private theorem sums_eq (indices : List ℕ) (w : ℕ → ℕ) (k : ℕ) :
    sums (indices.map w) k = (indices.sublistsLen k).map (fun s => (s.map w).sum) := by
  induction indices generalizing k with
  | nil =>
    cases k <;> simp [sums,List.sublistsLen_zero,List.sublistsLen_succ_nil]
  | cons i is ih =>
    cases k with
    | zero => simp [sums,List.sublistsLen_zero]
    | succ k =>
      simp [sums,List.sublistsLen_succ_cons,ih,List.map_append,List.map_map,
        Function.comp_def,Nat.add_comm]

private def lowValues (a b : ℕ) :=
  (clipped ((List.range 88).map v) 3 (a-2) (b-2)).map (·+2)

private def highValues (a b : ℕ) :=
  (List.range 6).flatMap (fun k =>
    let ups := (List.range' 51 17).map (fun i => v i - v 50)
    let downs := (List.range 51).map (fun i => v 50 - v i)
    (sums ups k).flatMap (fun u =>
      if u < b-156659319 then
        (clipped downs k (a-(156659319+u)) (b-(156659319+u))).map (fun d => 156659319+d+u)
      else []))

private def low (q : ℕ) : Prop := ∃ t ∈ (List.range 88).sublistsLen 3, q = (t.map v).sum + 2
private def high (q : ℕ) : Prop := ∃ k ≤ 5, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 17).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum

private theorem low_mem (a b q : ℕ) (lo2 : 2 ≤ a) :
    q ∈ lowValues a b ↔ (a ≤ q ∧ q < b) ∧ low q := by
  simp only [lowValues, List.mem_map, clipped_iff, sums_eq, low]
  constructor
  · rintro ⟨x,⟨lo,hi,t,mem,eq⟩,qeq⟩
    exact ⟨⟨by omega,by omega⟩,t,mem,by omega⟩
  · rintro ⟨⟨lo,hi⟩,t,mem,eq⟩
    exact ⟨q-2,⟨by omega,by omega,t,mem,by omega⟩,by omega⟩

private theorem high_mem (a b q : ℕ) :
    q ∈ highValues a b ↔ (a ≤ q ∧ q < b) ∧ high q := by
  simp only [highValues,List.mem_flatMap,List.mem_range,sums_eq,List.mem_map,high]
  constructor
  · rintro ⟨k,hk,u,⟨y,hy,uy⟩,found⟩
    split at found
    · obtain ⟨d,hd,eq⟩ := List.mem_map.mp found
      rw [clipped_iff,sums_eq,List.mem_map] at hd
      obtain ⟨lo,hi,x,hx,xd⟩ := hd
      exact ⟨⟨by omega,by omega⟩,k,by omega,x,hx,y,hy,by omega⟩
    · exact False.elim (List.not_mem_nil found)
  · rintro ⟨⟨lo,hi⟩,k,hk,x,hx,y,hy,eq⟩
    let d := (x.map (fun i => v 50-v i)).sum
    let u := (y.map (fun i => v i-v 50)).sum
    have total : q = 156659319+d+u := eq
    refine ⟨k,by omega,u,⟨y,hy,rfl⟩,?_⟩
    rw [if_pos (show u < b-156659319 by omega)]
    apply List.mem_map.mpr
    refine ⟨d,?_ ,total.symm⟩
    rw [clipped_iff,sums_eq,List.mem_map]
    exact ⟨by omega,by omega,x,hx,rfl⟩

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



inductive PointTrie where
  | leaf (points : List ℕ)
  | branch (zero one : PointTrie)
  deriving DecidableEq

def makeTrie : ℕ → List ℕ → PointTrie
  | 0, points => .leaf points
  | _+1, [] => .leaf []
  | k+1, q::qs =>
    .branch (makeTrie k (half k false (q::qs))) (makeTrie k (half k true (q::qs)))

def containsTrie (q : ℕ) : ℕ → PointTrie → Bool
  | _, .leaf points => points.contains q
  | k+1, .branch z o => containsTrie q k (if q.testBit k then o else z)
  | 0, .branch _ _ => false

theorem trie_spec (q depth : ℕ) (xs : List ℕ) :
    containsTrie q depth (makeTrie depth xs)=true ↔ q∈xs := by
  induction depth generalizing xs with
  | zero => exact List.contains_iff_mem
  | succ k ih =>
    cases xs with
    | nil => simp [makeTrie,containsTrie]
    | cons x xs =>
      cases h : q.testBit k <;> simp [makeTrie,containsTrie,h,ih,half]

def hitsAt (tree : PointTrie) (a b k : ℕ) : List ℕ :=
  let ups := (List.range' 51 17).map (fun i => v i - v 50)
  let downs := (List.range 51).map (fun i => v 50 - v i)
  (sums ups k).flatMap (fun u =>
    if u < b-156659319 then
      ((clipped downs k (a-(156659319+u)) (b-(156659319+u))).map
        (fun d => 156659319+d+u)).filter (fun q => containsTrie q 10 tree)
    else [])

def hits (tree : PointTrie) (a b : ℕ) : List ℕ :=
  (List.range 6).flatMap (hitsAt tree a b)

private theorem hit_spec (tree : PointTrie) (a b q : ℕ) :
    q∈hits tree a b ↔ q∈highValues a b ∧ containsTrie q 10 tree=true := by
  simp only [hits, highValues, List.mem_flatMap]
  constructor
  · rintro ⟨k,hk,h⟩
    simp only [hitsAt,List.mem_flatMap] at h
    obtain ⟨u,hu,good⟩ := h
    split at good
    · obtain ⟨inRow,keep⟩ := List.mem_filter.mp good
      refine ⟨⟨k,hk,u,hu,?_⟩,keep⟩
      rwa [if_pos ‹u < b-156659319›]
    · exact False.elim (List.not_mem_nil good)
  · rintro ⟨⟨k,hk,u,hu,good⟩,keep⟩
    refine ⟨k,hk,?_⟩
    simp only [hitsAt,List.mem_flatMap]
    refine ⟨u,hu,?_⟩
    split at good
    · rw [if_pos ‹u < b-156659319›]
      exact List.mem_filter.mpr ⟨good,keep⟩
    · exact False.elim (List.not_mem_nil good)

private theorem page_result (a b n m answer : ℕ) (L H : List ℕ) (T : PointTrie)
    (a2 : 2 ≤ a) (l : lowValues a b=L) (t : makeTrie 10 L=T) (h : hits T a b=H)
    (lowTally : tally 12 L=n) (hitTally : tally 12 H=m) (number : answer+m=n) :
    ((range b).filter (fun q => a≤q ∧ low q ∧ ¬ high q)).card=answer := by
  have membership (q : ℕ) : q∈H.toFinset ↔ q∈L.toFinset ∧ q∈highValues a b := by
    simp only [List.mem_toFinset,←h,hit_spec,←t,trie_spec,and_comm]
  have subset : H.toFinset ⊆ L.toFinset :=
    fun q hq => ((membership q).mp hq).1
  have shape : (range b).filter (fun q => a≤q ∧ low q ∧ ¬high q) =
      L.toFinset \ H.toFinset := by
    apply Finset.ext
    intro q
    constructor
    · intro mem
      obtain ⟨hb,ha,lowQ,negative⟩ := Finset.mem_filter.mp mem
      have inL : q∈L.toFinset := List.mem_toFinset.mpr
        (l ▸ (low_mem a b q a2).mpr ⟨⟨ha,Finset.mem_range.mp hb⟩,lowQ⟩)
      exact mem_sdiff.mpr ⟨inL,fun present =>
        negative ((high_mem a b q).mp ((membership q).mp present).2).2⟩
    · intro mem
      obtain ⟨inL,noHit⟩ := mem_sdiff.mp mem
      have v : q∈lowValues a b := l.symm ▸ List.mem_toFinset.mp inL
      obtain ⟨⟨ha,hb⟩,lowQ⟩ := (low_mem a b q a2).mp v
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb,ha,lowQ,?_⟩
      intro positive
      exact noHit ((membership q).mpr ⟨inL,(high_mem a b q).mpr ⟨⟨ha,hb⟩,positive⟩⟩)
  have cardL : L.toFinset.card=n := (tally_eq 12 _).symm.trans lowTally
  have cardH : H.toFinset.card=m := (tally_eq 12 _).symm.trans hitTally
  have cards := Finset.card_sdiff_add_card_eq_card subset
  rw [cardL,cardH] at cards
  exact (congrArg Finset.card shape).trans (Nat.add_right_cancel (cards.trans number.symm))


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def L : List ℕ := eval% lowValues 181825143 190213751
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def T : PointTrie := (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [189688832,184523776,182829056,184156160]) (.leaf [189858817,188473345,189448193,183212033,189472769])) (.branch (.leaf [188309506]) (.leaf [184561667,185110531,187956227,189613059,183855107,187370499]))) (.branch (.branch (.leaf [188621828]) (.leaf [184552453,183437317,182086661,185485317,188776453])) (.branch (.leaf []) (.leaf [182366215,185812999])))) (.branch (.branch (.branch (.leaf [187043848,188951560,182440968]) (.leaf [183904265,186472457,183910409,188450825,188275721])) (.branch (.leaf [182060042,186515466,185081866,182845450,188995594]) (.leaf [185579531,184496139,183480331,189415435]))) (.branch (.branch (.leaf [184848396,183931916,185248780,188824588,181875724,182177804]) (.leaf [188203021])) (.branch (.leaf [182363150,185661454,189286414]) (.leaf [186943503,185358351,189692943]))))) (.branch (.branch (.branch (.branch (.leaf [183409680,183354384,188239888]) (.leaf [188278801,183297041])) (.branch (.leaf [186246162,188550162,188221458,183771154,187286546]) (.leaf [188954643,184956947,188443667]))) (.branch (.branch (.leaf [184392724,186527764,186411028,188845076,188386324,182002708]) (.leaf [183383061,182267925,183798805])) (.branch (.leaf [183745558,188202006,181863446,183325718,182210582]) (.leaf [181861399,188867607])))) (.branch (.branch (.branch (.leaf [184651800,187439128,183870488,189590552,187219992,185464856]) (.leaf [186874905,187263001,186548249])) (.branch (.leaf [184789018,189905946]) (.leaf [183418907,184654875,188246043]))) (.branch (.branch (.leaf [186988572,182456348,184502300,187574300,185024540,186213404,188188700]) (.leaf [185067549,186352669])) (.branch (.leaf [186385438,182747166,183052318]) (.leaf [186323999,184640543,189070367,188819487,182423583])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [186455072,188276768,188294176]) (.leaf [189847585,189470753,187602977,187875361,183415841,186487841])) (.branch (.leaf [188071970,184881186,188245026,189416482]) (.leaf [184765475,183223331]))) (.branch (.branch (.leaf [188320804,189755428,190000164]) (.leaf [])) (.branch (.leaf [185474086,185855014]) (.leaf [183222311,186876967,186557479])))) (.branch (.branch (.branch (.leaf [186237992,184305704,185065512]) (.leaf [183024681,188668969,187530281])) (.branch (.leaf [183842858,184470570]) (.leaf [189739051,183164971,188767275,183921707]))) (.branch (.branch (.leaf [189656108]) (.leaf [186526765,186266669,185151533,188932141,182143021,182968365])) (.branch (.leaf [187517998,181882926,182189102]) (.leaf [185205807,183871535,182756399,182307887,185582639,187202607,181825583]))))) (.branch (.branch (.branch (.branch (.leaf []) (.leaf [183485489,186466353])) (.branch (.leaf [184637490,188247090,184272946]) (.leaf [185007155,186214451,188189747,184156211]))) (.branch (.branch (.leaf [188539956,183884852]) (.leaf [188809269,188833845,188734517])) (.branch (.leaf [183969846,189917238,185967670,188216374]) (.leaf [190013495,188974135,182110263,188621879])))) (.branch (.branch (.branch (.leaf [182940728,188434488,181923896,182940728]) (.leaf [183913529,182798393])) (.branch (.leaf [188742714,183030842,186102842]) (.leaf [186283067]))) (.branch (.branch (.leaf [186187836,182890556,187527228]) (.leaf [188853309,185591869,188037181])) (.branch (.leaf [183374910,185707582,185144382]) (.leaf [188776511]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [183401536]) (.leaf [182434881])) (.branch (.leaf [185358402,181963842,186466370,188283970,182172738]) (.leaf []))) (.branch (.branch (.leaf [183846980]) (.leaf [184796229,185496645,189744197,183771205,187286597,185883717])) (.branch (.leaf [184619078,187684934,184766534]) (.leaf [182002759,188350535])))) (.branch (.branch (.branch (.leaf [182371400,189300808,184993864]) (.leaf [182272073,184273993,182946889,186018889])) (.branch (.leaf [184556618,187951178,188657738,188867658]) (.leaf [189741131]))) (.branch (.branch (.leaf [188951628,188735564]) (.leaf [188198989])) (.branch (.leaf [182111310]) (.leaf [188553295,183402575,181906511]))))) (.branch (.branch (.branch (.branch (.leaf [184685648,182492240,188326992,187534416]) (.leaf [182970449,187213905,188200017])) (.branch (.leaf [184866898,188491858,182413394]) (.leaf []))) (.branch (.branch (.leaf [183431252,182316116,190032980,184648788,188019796]) (.leaf [185018453,184682581])) (.branch (.leaf [190197846,185887830,188777558]) (.leaf [182579287,186673239,182287447])))) (.branch (.branch (.branch (.leaf [186052696,185098328]) (.leaf [188402777])) (.branch (.leaf [183148634,185263194,182294618,188294234]) (.leaf [184138843,184764507]))) (.branch (.branch (.leaf [189861980,189688924]) (.leaf [])) (.branch (.leaf [189853790,190000222]) (.leaf [189283423])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [186010720,184793184,183678048,185855072,182968416]) (.leaf [188775521,182329441])) (.branch (.leaf [184149090,185065570]) (.leaf [185462883,188818531,184189027,189480035,188272739]))) (.branch (.branch (.leaf [182236260,188668004,189356132,182845540]) (.leaf [183848037,184353893])) (.branch (.leaf [183730278,189656166]) (.leaf [185503847,188654695])))) (.branch (.branch (.branch (.leaf [184800360,185491560,184376424,185446504]) (.leaf [182472809,184466537,188819561,184982633])) (.branch (.leaf [186066026,188607594]) (.leaf [183758955,182643819,182940779]))) (.branch (.branch (.leaf [186012780,184093804,182762604]) (.leaf [184543341,186461293,181931117,184156269])) (.branch (.leaf [182076526]) (.leaf [188210287]))))) (.branch (.branch (.branch (.branch (.leaf []) (.leaf [181917809,188295281,187523185,188621937])) (.branch (.leaf [182752370,188606578,188188786]) (.leaf [189723763,183401587,189272179]))) (.branch (.branch (.leaf [184554612]) (.leaf [183804021,187319413,190001269])) (.branch (.leaf [188031094]) (.leaf [183968887,187484279,182035575,185856119])))) (.branch (.branch (.branch (.leaf [185110648,185214072,185883768]) (.leaf [187036793,183976057,182200441,183293049,183815289,185066617])) (.branch (.leaf [184212602,185132154,188007546,188644474,188390522,188900474,181879930,185472122,188391546,188350586]) (.leaf [189474939,182828155]))) (.branch (.branch (.leaf [189890684,183612540,183018620,189784188,189065340,182946940,186018940,181847164]) (.leaf [189657213])) (.branch (.leaf [183545982,184004734,182889598]) (.leaf [188387455,187035775,186921087,183771263,187286655])))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [185100416,181989504]) (.leaf [186023041,185992321,183991425,189294721,182002817])) (.branch (.leaf [185592962]) (.leaf []))) (.branch (.branch (.leaf [189657220,182258820,184157316,188867716,188200068]) (.leaf [185954437])) (.branch (.leaf []) (.leaf [185858183,188075143,189576327])))) (.branch (.branch (.branch (.leaf [188744840,187640968,185481352,188622984,184682632,183209096]) (.leaf [188755081,188306569])) (.branch (.leaf [182287498]) (.leaf [183662731,182009995,186034315]))) (.branch (.branch (.leaf [182459532,190118028,186189964,188614796]) (.leaf [186559629,186582157,188557453])) (.branch (.leaf [187668622,185809038]) (.leaf [188442767,188714127]))))) (.branch (.branch (.branch (.branch (.leaf [183001232,183797904,183907472]) (.leaf [183360657,187946129,185103505,188509329,181862545])) (.branch (.leaf [185473170,183166098]) (.leaf [182470803,186491027,182174867]))) (.branch (.branch (.leaf [182329492]) (.leaf [])) (.branch (.leaf [182179990,183772310,187287702]) (.leaf [182504599,188841111])))) (.branch (.branch (.branch (.leaf [184952984,186536088,182003864]) (.leaf [188546201])) (.branch (.leaf [189693082,182968474]) (.leaf [183728283,182973595,188868763]))) (.branch (.branch (.leaf [187079836]) (.leaf [183138461,182839453])) (.branch (.leaf [182038686]) (.leaf [])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [181831840]) (.leaf [])) (.branch (.leaf [181996706]) (.leaf [184641699,183434403,181939363]))) (.branch (.branch (.leaf []) (.leaf [186572965,183599269,182940837,188188837])) (.branch (.leaf [189103270,185552038,189272230,182420646]) (.leaf [187283623,189751463,186452135])))) (.branch (.branch (.branch (.leaf [185916584]) (.leaf [183458985])) (.branch (.leaf [186081450,184718506,188383402]) (.leaf [188083371,184431787,185088171]))) (.branch (.branch (.leaf [184316076,183975084,188548268,182979756,186051756,188665004]) (.leaf [188245165,182786221,189024429,183401645])) (.branch (.leaf [185887918,182134958,189572270,183144622,186216622,183487662,182372526]) (.leaf [183740591,181847215]))))) (.branch (.branch (.branch (.branch (.leaf [183236784,189145264,187526320]) (.leaf [182933681,182969521])) (.branch (.leaf [186913970,183809202,185883826]) (.leaf [183391411,188544179,189600947,188485811,181873843,183308467]))) (.branch (.branch (.leaf [188500148,188232884,188350644]) (.leaf [186084533,189537461])) (.branch (.leaf [181847222,183529654,188397750,182946998,186018998,187199670]) (.leaf [])))) (.branch (.branch (.branch (.leaf [189537464,184715448,183337144,182222008,186462392]) (.leaf [184634553])) (.branch (.leaf [187612346,184880314,182320314,185004218]) (.leaf [182589627,183509179,184722619,183209147]))) (.branch (.branch (.leaf [184686780,182485180,182941884,188306620]) (.leaf [183181501,185879741,188212413])) (.branch (.leaf [182617278,183280830,189749438,182311102,188200126]) (.leaf [182354111,182527167]))))))) (.branch (.branch (.branch (.branch (.branch (.leaf []) (.branch (.leaf [182095042,184682690]) (.leaf [187134147,188628163,181888195,183907523]))) (.branch (.branch (.leaf [186832068,185531588,188537028,182362308,183402692,182287556]) (.leaf [188280005])) (.branch (.leaf [185213126,182327494,187827398,189676742,182527174,182174918]) (.leaf [181987527])))) (.branch (.branch (.branch (.leaf [184636616,188634312,183350472,184706248]) (.leaf [182168777,185884873])) (.branch (.leaf [184256714]) (.leaf [188662987,188326091,184989899,188351691]))) (.branch (.branch (.leaf [184170700,188386508,188100812]) (.leaf [182463693,189465805,182948045,186020045])) (.branch (.leaf [182061262,182788302,187597006,182329550]) (.leaf []))))) (.branch (.branch (.branch (.branch (.leaf [186125520,182779088]) (.leaf [189141201,183149777,186223825,181837009])) (.branch (.leaf [184219858]) (.leaf [185270483,185434323,187530451]))) (.branch (.branch (.leaf [188195028,183297236,188196052]) (.leaf [189083861,183467221,188243157,184380629,182293717,188201173,188221653])) (.branch (.leaf [185999574,188507350,189305046,181903574]) (.leaf [190024919,186474711,189364439,188386519,188450007])))) (.branch (.branch (.branch (.leaf [182857944,189469912,183536856]) (.leaf [185765081,186687705,184683737,183325913,182210777,183479513,182420697])) (.branch (.leaf [184409306,183294170,186452186]) (.leaf [183138523,182288603,188016859]))) (.branch (.branch (.leaf [188398812]) (.leaf [183928029,189502685,188296413])) (.branch (.leaf [184525022,186263774,188239070]) (.leaf [190190815,181880031,188188895])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [189272288]) (.leaf [182337761,182044897])) (.branch (.leaf [186410210,188990690]) (.leaf [184591587]))) (.branch (.branch (.leaf [187756772]) (.leaf [182255845,182330597])) (.branch (.leaf [187952358,189280486]) (.leaf [182761703])))) (.branch (.branch (.branch (.leaf [189475048]) (.leaf [181847273,187199721])) (.branch (.leaf [184738026,185350378,189476074]) (.leaf [185052395,186302699,189818091,183415019,183241963]))) (.branch (.branch (.leaf [188339436,184634604]) (.leaf [188687597,184534253,183406829,188333293,185004269])) (.branch (.leaf [188504302,188275950]) (.leaf [183824623,185379055,184263919,189473007]))))) (.branch (.branch (.branch (.branch (.leaf [187534576,189935856,185897200,186420464,187440368,184140016,187655408,188995824,183443696,182328560,189415664]) (.leaf [])) (.branch (.leaf [184025330,182371570,185825522,181825778]) (.leaf [187498739,182909171,183940339]))) (.branch (.branch (.leaf [182556916,184323316]) (.leaf [189236469,184105205,183209205])) (.branch (.leaf [182207734,188206326,188189942,188306678]) (.leaf [188784887,182305015,189273335])))) (.branch (.branch (.branch (.leaf [189046008,182372600]) (.leaf [189481209,182160633])) (.branch (.leaf [189037818]) (.leaf [186545403,187412731,181876987]))) (.branch (.branch (.leaf [184067324]) (.leaf [187309309,188562685,183907581])) (.leaf [])))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [185608448,186270976,181848320,188246272,182174976]) (.leaf [188826881,185468161,186213633])) (.branch (.leaf [182825218]) (.leaf [187873539,182575363]))) (.branch (.branch (.leaf [184524036]) (.leaf [])) (.branch (.leaf [185499910]) (.leaf [188821767,188196103])))) (.branch (.branch (.branch (.leaf [181882120,183878920]) (.leaf [189961481,181943561,182453513,182773001,185808137,181903625])) (.branch (.leaf [182382858,186485002,185457930]) (.leaf [183337227,182618379]))) (.branch (.branch (.leaf [187418892,186649868,183210252]) (.leaf [188307725])) (.branch (.leaf [188016910]) (.leaf [185624847,185477391]))))) (.branch (.branch (.branch (.branch (.leaf []) (.leaf [185472273,188863761])) (.branch (.leaf [185414930]) (.leaf [189285651,186149139,190003475,182420755]))) (.branch (.branch (.leaf [187542804,188545300,183908628,186452244]) (.leaf [188555541])) (.branch (.leaf [181841174,183309590,184330518]) (.leaf [188842263,182289687,183585047,182176023,184273175,183794967])))) (.branch (.branch (.branch (.leaf [190154008,189154584,181859608]) (.leaf [183222553,185933081,188792089,187232537,189280537])) (.branch (.leaf [186759450,188734746]) (.leaf [189551899,186116379,187397403,182167835]))) (.branch (.branch (.leaf [188344604,184667420,186478876,182110492]) (.leaf [185326877,185037085])) (.branch (.leaf [182779166,188415262,183770398,184832286,188837150]) (.leaf [186942751,185201951])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [186366240,190050592]) (.leaf [189917473])) (.branch (.leaf [183562530,189699362,185478434,188550434,185905442]) (.leaf [184946979,186252579,188834083,187199779]))) (.branch (.branch (.leaf [182357284,186801444,185115940,188776740]) (.leaf [188719397])) (.branch (.leaf [189701414,183037222,184634662]) (.leaf [184226087,184191271,183315751,186387751,185004327])))) (.branch (.branch (.branch (.leaf [189196584,184417576,189706536]) (.leaf [188070185])) (.branch (.leaf [182421802]) (.leaf [185645355,181950763,185819435,187525419,186453291,185446699]))) (.branch (.branch (.leaf [183817516,186530092,188883244,188381484]) (.leaf [182185261])) (.branch (.leaf [187214126,183912750,189521198,189747502]) (.leaf [183846191,184206639,188568879]))))) (.branch (.branch (.branch (.branch (.leaf [184818992]) (.leaf [185729329,182170929])) (.branch (.leaf [184880434]) (.leaf [185405747,185051443,188672307,188661043,186461491]))) (.branch (.branch (.leaf [187082036,182759732]) (.leaf [182656309,182825269])) (.branch (.leaf [182535478,188342582,186292534,188556598,183304502]) (.leaf [188228919])))) (.branch (.branch (.branch (.leaf [189316408,189743416,188211512]) (.leaf [188349753,181936441,188393785])) (.branch (.leaf [184860986,184032570,187547962,187200826]) (.leaf [182101307,183333179,182218043]))) (.branch (.branch (.leaf [186838332]) (.leaf [189322557,184635709])) (.branch (.leaf [182996286,188351806,188049726,185005374]) (.leaf [182698303,189129023,186319167,188294463]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [188214592]) (.leaf [187499841,184314177,185383233,184158529,183821633,187337025,188196161])) (.branch (.leaf [185564482,190057794]) (.leaf [185478467,188709187,182053187,190000451,181903683]))) (.branch (.branch (.leaf [185912644,182167876]) (.leaf [182155589,189848901,181950789,185855301])) (.branch (.leaf [183227718,185123142,188918086]) (.leaf [184792391,184032583,185065799])))) (.branch (.branch (.branch (.leaf [182939976,188016968]) (.leaf [189313353])) (.branch (.leaf [189713738,183795018]) (.leaf [187681099,189478219,189656395,181859659]))) (.branch (.branch (.leaf [183493964,188276044]) (.leaf [181891405,182374733,187536717])) (.branch (.leaf [181961038,186684750,189492558]) (.leaf [185531727]))))) (.branch (.branch (.branch (.branch (.leaf [190132560,188557648]) (.leaf [189641041,184213841])) (.branch (.leaf [189343058,184985938,184156498]) (.leaf [189803859,184443219,188379475,184998227,188513619,189280595]))) (.branch (.branch (.leaf [181833044]) (.leaf [183229781,184378709,188679509,186472789])) (.branch (.leaf [188954966,186646870,188622166]) (.leaf [182520151])))) (.branch (.branch (.branch (.leaf [187251032,190094680,188840280,188197208]) (.leaf [])) (.branch (.leaf [182216026,188222810,187526490,181904730]) (.leaf [183905627,188124507,188192091]))) (.branch (.branch (.leaf [188796252,183018844,182290780]) (.leaf [186768733,188433757])) (.branch (.leaf [188485982,188006750,186401118]) (.leaf [182842719,188018015])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [185611616,183202144]) (.leaf [185740641])) (.branch (.leaf [188882274]) (.leaf [184366435,187360611,183828835,187344227,188394851]))) (.branch (.branch (.leaf [187349348,190202212,183771492,187286884]) (.leaf [182060389,182858085,185484645,189475173])) (.branch (.leaf [188946790,183577958,182179174,181939558,182003046]) (.leaf [183022951,188675431,182991207])))) (.branch (.branch (.branch (.leaf [186848616,186443112,186274152,183662952,188925288]) (.leaf [182940009,187097449,186439017,186892649,188867945])) (.branch (.leaf [181923178,185653610,189281642]) (.leaf [188705131,184702315]))) (.branch (.branch (.leaf [184706412,181849452]) (.leaf [186145133])) (.branch (.leaf [189227374,190097774,184276334,182758766]) (.leaf [188492143,188048751,189167983,188611951,183452015,182825327]))))) (.branch (.branch (.branch (.branch (.leaf []) (.leaf [183710065,182543729,183208305,186280305,183641457,188205425])) (.branch (.leaf []) (.leaf [186585459,185570675,189011315,185493875]))) (.branch (.branch (.leaf [188667252,185934196]) (.leaf [184744309])) (.branch (.leaf [183776630,189754742,188401014]) (.leaf [])))) (.branch (.branch (.branch (.leaf [182997368,186069368]) (.leaf [188714361,184167801,189209977,188461433])) (.branch (.leaf [188239226,183827834]) (.leaf [186712443,181892475,183490939]))) (.branch (.branch (.leaf [189106556,183992700,185467260]) (.leaf [189476221,184317309,187832701,184943997,182057341])) (.branch (.leaf [183775614,183026046]) (.leaf [184234367,184952191,182548863,182968703])))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [188983680,188250496]) (.leaf [184628609,181839233,190105985,185889153])) (.branch (.leaf [189413762,188853634]) (.leaf [189806979,185960835]))) (.branch (.branch (.leaf [186184068,182789508,184733060,183795076]) (.leaf [184635781,189077893,186820997,185171333,181859717])) (.branch (.leaf [182142342,187110790,188437894,182337926,182826374]) (.leaf [182152583,184359303,187874695,189486471])))) (.branch (.branch (.branch (.leaf [186875272,189577608]) (.leaf [185473417,189646217,182590857,189761929,182998409])) (.branch (.leaf [189106570,182462858,184173962,187245962,187991434,185476490,182941066]) (.leaf [188134795,181881227]))) (.branch (.branch (.leaf [189455756,188626316]) (.leaf [183146893,188013965,185453965])) (.branch (.leaf [187912590,188192142]) (.leaf [189731215,187322767,182290831]))))) (.branch (.branch (.branch (.branch (.leaf [184262032,182379920,188287376,185805200]) (.leaf [186533265,183459217])) (.branch (.leaf [187166098,186927506,189763986,189427090,183401874]) (.leaf [187535763]))) (.branch (.branch (.leaf [186040724,187568532,188727700]) (.leaf [183607701,183276949,182786453,185953685,187218325])) (.branch (.leaf [183763350,185909654,185941398]) (.leaf [184121751,188021143,185003415,188677527,185884055])))) (.branch (.branch (.branch (.leaf [183514520,185373080,188408216]) (.leaf [187231641,186375577,188836249,188350873])) (.branch (.leaf [190127514,186089882,188160410,183880090,186288538,183004570,186076570,188450202]) (.leaf [189533595,183796123,182947227,186019227,188542363]))) (.branch (.branch (.leaf [186501532,185623964,185499036,181860764,183479708]) (.leaf [182220189,189061533,187679133,184563101])) (.branch (.leaf [183720350,185478558]) (.leaf [188292511])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [190089632]) (.leaf [188983713,185850273,185882017,188239265,182758817])) (.branch (.leaf [190161314,183556514,183877026,187392418,189322658,188257698]) (.leaf [186788259,183486883,182633891,187606435,186225059,188200355]))) (.branch (.branch (.leaf [189726116,186322340,182108580]) (.leaf [])) (.branch (.leaf [187224486,184740262]) (.leaf [184592807,184589735,188973479,184682919])))) (.branch (.branch (.branch (.leaf [183389608,182345128]) (.leaf [186342825,189746601,182287785])) (.branch (.leaf [187442602]) (.leaf [187249067,183947691,186542507,181897643]))) (.branch (.branch (.leaf [182967724,185487788]) (.leaf [186098093,182181293,186534317,183528877])) (.branch (.leaf [188825006,185238958,188754350,188660142]) (.leaf [185053615,185744815,184435119]))))) (.branch (.branch (.branch (.branch (.leaf [189731248,186429872,183470512,188292528]) (.leaf [188567985,188276145])) (.branch (.leaf [184430002,185888178,188960178,185532850,182347186,182760882,189359538,188896690,182387122,188564914,187522482]) (.leaf [183597491,189415859,182329779]))) (.branch (.branch (.leaf [187535796,183493044,186565044,182272436]) (.leaf [183989685])) (.branch (.leaf [185937334,189452726,185002422]) (.leaf [183893431,183909815,183259575])))) (.branch (.branch (.branch (.leaf [181843384,184168888,188357048]) (.leaf [184204729,187720121,188385721,184284601])) (.branch (.leaf [182089146,183459258,184835514,186471866,186458554]) (.leaf [182436283,188847547]))) (.branch (.branch (.leaf [187085244,183368124,188938684,182248892,188746172]) (.leaf [183287229,185380285,183074237,183300541])) (.branch (.leaf [183535038,186607038,189301182,187542974,182121918,188224958]) (.leaf [183957951,182323647,188208575]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [185228736,188389824]) (.leaf [182488513])) (.branch (.leaf [182225346,183329218,182214082]) (.leaf [184157635,188246467,185805251]))) (.branch (.branch (.leaf [189941188,189649348,189329860,186213828,188189124]) (.leaf [185754053,187297221,189272517])) (.branch (.leaf [185434566,188788166]) (.leaf [188411335,188275143])))) (.branch (.branch (.branch (.leaf [182031816,181994952,188393928,183046600,181946824,188192200]) (.leaf [184436169,182290889])) (.branch (.leaf [185270730,189533642]) (.leaf [189757899,182164939]))) (.branch (.branch (.leaf [184686028,184450508,187965900,182875596]) (.leaf [181904845,184985037])) (.branch (.leaf [182682062,181847502,188542414]) (.leaf [184426959,186713551]))))) (.branch (.branch (.branch (.branch (.leaf [181972432,183507408,188671440]) (.leaf [187091409,185134545,182791633])) (.branch (.leaf [184536530]) (.leaf [183439827,182956499]))) (.branch (.branch (.leaf [184408532,183401940]) (.leaf [185989589,182471125,187525589])) (.branch (.leaf [187019734,186502614,188191190]) (.leaf [188456407])))) (.branch (.branch (.branch (.leaf [187648472,181891544,183349720]) (.leaf [187908569,183052761,186124761,183266777])) (.branch (.leaf [188266970,188364250,184273370,183209434]) (.leaf [185356763,185933275,190162395,186331611,181829083,188306907,182758875]))) (.branch (.branch (.leaf [185106908,184869340]) (.leaf [186017245,189556189,188734941])) (.branch (.leaf [189818334,187461086,188393950]) (.leaf [190179807,183374303,185227743,188193247,182110687])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [183194080,182291936]) (.leaf [187351521,184895969,183965153,188305889])) (.branch (.leaf [185265634,183907810]) (.leaf [189637091,189818339]))) (.branch (.branch (.leaf [188875236,185567716,187028964,182232548]) (.leaf [184414693,187486693,184788453,187250149,190011877,182175205,187522533])) (.branch (.leaf []) (.leaf [182720999,183647719,183835111,182393319,185866727,188776935])))) (.branch (.branch (.branch (.leaf [188427752,187679208,189860328,184685032]) (.leaf [187057641,188049897,185942505,185054697,188286441,185077225])) (.branch (.leaf [184318442]) (.leaf [185487851]))) (.branch (.branch (.leaf [190109164,186317292,189472236]) (.leaf [185113069,188185069,189667821,186458605])) (.branch (.leaf [182343150,188784110]) (.leaf [184372719,189884911,184996335]))))) (.branch (.branch (.branch (.branch (.leaf [182728176,186326512,183380464,186452464]) (.leaf [186150385,184391153,182435313])) (.branch (.leaf [183620082,182759922,188208626]) (.leaf [183755251,185838067]))) (.branch (.branch (.leaf [187839988,183940596,187268596,188852724,185548276,184167924]) (.leaf [184163829,186002933])) (.branch (.leaf [182228470]) (.leaf [184552951,184833527,188426743,182478327,187536887])))) (.branch (.branch (.branch (.leaf [182406648,189302264,186509816,188633592,182420984,188202488]) (.leaf [186848761,186452473])) (.branch (.leaf [187679226,185195002,185861626,184080890]) (.leaf [186231291,184453627]))) (.branch (.branch (.leaf [187315708,185116156,183933436,187448828,188457468]) (.leaf [190057981,184888829,183797245,185805309])) (.branch (.leaf [182721022,182164990,188894718,188575230,183486974,182164990]) (.leaf [189167103,186563071])))))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [188031488,188740096,188405248]) (.leaf [184649217,190046721,189029889])) (.branch (.leaf [185557506,188294658]) (.leaf [182202883,188016131,183626243,186698243,188278275,189378051,188246531,185464323]))) (.branch (.branch (.leaf [186923524]) (.leaf [185349637,186349061,187568645,184495621,181954053])) (.branch (.leaf [183782918,187298310,190000646]) (.leaf [185820679,185206279,187257351])))) (.branch (.branch (.branch (.leaf [184685064,190212616,182763016,182014472,185855496,187200008,188542472]) (.leaf [186938889,188191241])) (.branch (.leaf [184692234,188067338,185065994]) (.leaf [181876235,186149387,185061899,188879371,184634891]))) (.branch (.branch (.leaf [188825100,182774284,185004556]) (.leaf [182590989,186809869])) (.branch (.leaf [189541902,189656590]) (.leaf [185361935]))))) (.branch (.branch (.branch (.branch (.leaf [185396752,187935248,187171344,189393424]) (.leaf [182949393,182966801,188917265,185473553])) (.branch (.leaf [189292050,186998290,181887506]) (.leaf [189897235,182574611,188283411]))) (.branch (.branch (.leaf [183201300,185450004,185806356]) (.leaf [184045077,189330965,187555349,189423125,184156693])) (.branch (.leaf [185953814,188912150,185240086]) (.leaf [189281815,187720215,183130647])))) (.branch (.branch (.branch (.leaf [183314968]) (.leaf [183922201,188412441,188622361])) (.branch (.leaf [183758362,189705754]) (.leaf [183008795]))) (.branch (.branch (.leaf [189243932,187040284]) (.leaf [183265821,190118429,186491421])) (.branch (.leaf [189293086,187908638]) (.leaf [188682783,186762783,190140959,182605343,186656287,185973279,188543519,187522591,189472287])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [182565408,186453536,187119136,184013344,188833312]) (.leaf [187745825,185183777,189827617,183317025,182980129])) (.branch (.leaf [187426338,187575842,183103010,188241442]) (.leaf [186487331,187945507,182280739]))) (.branch (.branch (.leaf [185180708,188406308]) (.leaf [186190373,185550373,189774373,188253733])) (.branch (.leaf [188741158,183345702,182230566,186221094,188196390]) (.leaf [189216295,186537511,181961255,183771687,187287079,186458663])))) (.branch (.branch (.branch (.leaf [184855080,188370472,181903912]) (.leaf [182003241])) (.branch (.leaf [183086634,183563818]) (.leaf [186209835,182853163,187787819,188202539]))) (.branch (.branch (.leaf [186566188,184013356,185375276,182377004,185451052,184274476,188074540,182952492,188868140,188208684]) (.leaf [188128813,189951533,188017197])) (.branch (.leaf [183951918,185222702,182197806]) (.leaf [183312943,189677103,189078063,185592367,183642671,186045999]))))) (.branch (.branch (.branch (.branch (.leaf [188513840,182749744,182362672,188740144,189743664]) (.leaf [187230769,183927345,181850673,182875697])) (.branch (.leaf []) (.leaf [183109171,186181171]))) (.branch (.branch (.leaf [187991604,183413300]) (.leaf [184822325,188657205])) (.branch (.leaf [182526518,187523638,185464374]) (.leaf [184341047,186558007,189338167])))) (.branch (.branch (.branch (.leaf [189222456,189946424,183299640,189280824,182165048]) (.leaf [185895481,188560953,188224057])) (.branch (.leaf [182659642]) (.leaf [189486651,185655867,189178427,182135355,188362299,188388923]))) (.branch (.branch (.leaf [184280636]) (.leaf [182591037,185824829,189340221,188859965,182958653,186030653,183328317,182213181])) (.branch (.leaf [183889470,187404862,186459710]) (.leaf [181832255,183497279,184056383,184844863,181845567,188742207]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [182121024]) (.leaf [185342529,183346753,182449729,182117953])) (.branch (.leaf [189148738,187718210,183888450,182968898]) (.leaf [187919939,184052291,188985923,188209731,188191299]))) (.branch (.branch (.leaf [185473604]) (.leaf [185066053])) (.branch (.leaf [184726086,188563014,187305542,183845446]) (.leaf [185903687,184319559,185290311,181910087])))) (.branch (.branch (.branch (.leaf []) (.leaf [181879369,188993097,181924425,184740425,184694345,188784201])) (.branch (.leaf [184586826,185110090]) (.leaf [185062987,188618315,182491723,182299211]))) (.branch (.branch (.leaf [183127628]) (.leaf [189260365,182854221,187606605,182941261])) (.branch (.leaf [185366094,184024654,186885710,188272206]) (.leaf [189505103,181942863,182166095]))))) (.branch (.branch (.branch (.branch (.leaf [188605008]) (.leaf [183161425,182340177,189826641,189669969])) (.branch (.leaf [188667474]) (.leaf [184567379,181966419,182882899,188833363]))) (.branch (.branch (.leaf [182825556,184982100]) (.leaf [185473621,186102357,182172245,182341205,183402069])) (.branch (.leaf [184822358,186472022,184485462,188474966,181828182]) (.leaf [186307159,185185879])))) (.branch (.branch (.branch (.leaf [189740632,185022040]) (.leaf [189859417,183278169,183086681,189472345])) (.branch (.leaf [189365850,183310938,188192346,185884250]) (.leaf [186967643,189868635,188235355]))) (.branch (.branch (.leaf [186950236,187545180,188351068,187522652]) (.leaf [186800733,187633245,189434461,188400221])) (.branch (.leaf [186683998,187170398,182947422,186019422]) (.leaf [186767967,184030815,187102815,182214239,183339615,182224479])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [185068128]) (.leaf [187131489,185437793])) (.branch (.leaf []) (.leaf [183849571,184994403,189743715]))) (.branch (.branch (.leaf [189250148,183059044,188301924]) (.leaf [181973605,182160997,188202597,188391013])) (.branch (.leaf [182009446,185497190,188200550]) (.leaf [189283943])))) (.branch (.branch (.branch (.leaf [185179752,189868648,185662056,183852648,190007912,188657256]) (.leaf [183498345,188336745,181917289,183795305])) (.branch (.leaf [186279530,185862762,184683114,181859946]) (.leaf [185455211,185766507,188122731]))) (.branch (.branch (.leaf [183519852,185073260,182287980]) (.leaf [183371373])) (.branch (.leaf [184402542,186690158,186174062]) (.leaf [189875823]))))) (.branch (.branch (.branch (.branch (.leaf [181964400,187937392,187879024,181858928,189663856,189473392,185464432]) (.leaf [184787569,183385713,186002033])) (.branch (.leaf [183371378]) (.leaf [185313907,188468851]))) (.branch (.branch (.leaf [185000564,188072564,185683572,185506420]) (.leaf [183065205,186137205])) (.branch (.leaf [185671286,189386358,182329974]) (.leaf [189484663,183413367,184163959])))) (.branch (.branch (.branch (.leaf [187775608,190017144,185466488,181839480]) (.leaf [187027065,188911225])) (.branch (.leaf [182846074,184069754]) (.leaf [188699259,188629627]))) (.branch (.branch (.leaf [183220860,188203644]) (.leaf [184831613,182337149,188318333])) (.branch (.leaf [188686974,185473662]) (.leaf [190183039])))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [186736256,182359680]) (.leaf [182360705,184031873,184800897,188272257])) (.branch (.leaf [187836034,183544450,184341122,188450434]) (.leaf [182405763,188866179,188453507]))) (.branch (.branch (.leaf [184141444,182552196,183919236]) (.leaf [181961349,189031045,183483013])) (.branch (.leaf [183093894]) (.leaf [182186631,185465479,184982151])))) (.branch (.branch (.branch (.leaf [189272712]) (.leaf [184391305,183778953,187294345])) (.branch (.leaf [188242570]) (.leaf [190054027,182341259,182010507]))) (.branch (.branch (.leaf [187457164,184383116]) (.leaf [189394573,189714061,182447757,188833421])) (.branch (.leaf [186636942,183792270,188875406]) (.leaf [187326095,185449103,187522703]))))) (.branch (.branch (.branch (.branch (.leaf [188675728,187891344,182582928,188188304]) (.leaf [182059665,186614417,181847697])) (.branch (.leaf [182931090]) (.leaf [188990099,189776531]))) (.branch (.branch (.leaf [182792852,188304020,182708884]) (.leaf [187337365,185184917,188696213,189941397,185474709])) (.branch (.leaf [182376086,183020182]) (.leaf [184880791,183765655])))) (.branch (.branch (.branch (.leaf [182057624,186827416,188690072,188391064]) (.leaf [])) (.branch (.leaf [182462106,188854938,182432410,188279450]) (.leaf [188204699,186463899]))) (.branch (.branch (.leaf [183794332,189419164]) (.leaf [183517853,182809245,188577437,183209629,189743773])) (.branch (.leaf [186161822,188285598,189714078,183074462,184293022,188307102]) (.leaf [186009247,189390495])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [181948064,189959840,187361952]) (.leaf [183058081,185011873])) (.branch (.leaf [185263778,188657314]) (.leaf [184796835]))) (.branch (.branch (.leaf [184696484,182305444,185166500,182976164,188834468]) (.leaf [183908005])) (.branch (.leaf [188746406,184991398]) (.leaf [183900839])))) (.branch (.branch (.branch (.leaf [183122600,181965480,182175400]) (.leaf [188081833,183107241,183258793,182533801])) (.branch (.leaf [187211434]) (.leaf []))) (.branch (.branch (.leaf [187211436,188249772]) (.leaf [183675565,182348461,184646317,186217133,188192429])) (.branch (.leaf [185015982,182291118]) (.leaf [188791471,186591919,183574191,183985839,182948527]))))) (.branch (.branch (.branch (.branch (.leaf [183451312,185759408,183380656]) (.leaf [188305073,185460401])) (.branch (.leaf [187636402]) (.leaf [189775539,185262771,188469939,181959347]))) (.branch (.branch (.leaf [183563956,183327412,188560052,189744820]) (.leaf [183409333,182294197])) (.branch (.leaf [183597750]) (.leaf [185014967,183409335])))) (.branch (.branch (.branch (.leaf [183323320,186066616]) (.leaf [186568377,185179833,188658361])) (.branch (.leaf [183885498]) (.leaf [185961147,182421179,188272315]))) (.branch (.branch (.leaf [184972988,184423100,183504572,184025788,185891516,186452668]) (.leaf [187536061])) (.branch (.leaf [182027966,184228542,188358334]) (.leaf [182293183,182816447,185855679,187555519,183296703]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [189379264,182227648,182954688,186026688,182759104,188221120]) (.leaf [187720385,184982209])) (.branch (.leaf [188385986]) (.leaf [185925315,188803779,184276675]))) (.branch (.branch (.leaf [183325380,182210244]) (.leaf [183773893,189502149,185232069,188179141])) (.branch (.leaf [189937350,189936326,188738246]) (.leaf [188454599,183649991,182836935])))) (.branch (.branch (.branch (.leaf [182069960,188423880,188207816,182113992]) (.leaf [182149833,187522761])) (.branch (.leaf [189841098,188588746,188592842,181915338,181941962,188188362]) (.leaf [187036363,187200203]))) (.branch (.branch (.leaf [189096652,188283596,184690380]) (.leaf [183730893,187653837])) (.branch (.leaf [186707662,182295246,184635086]) (.leaf [182910671,185718479,188028623,185004751]))))) (.branch (.branch (.branch (.branch (.leaf [186088144,189442768,188780240]) (.leaf [187032273,184474321,182878929])) (.branch (.leaf [188505810,182538962,188273362,188391122]) (.leaf [186570451]))) (.branch (.branch (.leaf [189945556]) (.leaf [183504597])) (.branch (.leaf [188463830,188571350]) (.leaf [185700055])))) (.branch (.branch (.branch (.leaf [189552344,182337240,184983256]) (.leaf [187901657,183304921])) (.branch (.leaf [187783898,189292250]) (.leaf []))) (.branch (.branch (.leaf [184478428,187074268,187995868,189769436]) (.leaf [181825245])) (.branch (.leaf []) (.leaf [182435551,187295455])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [182282976,187908832,182202080,187523808]) (.leaf [189722337,181957345,189253345,185833185,185862881,187572961,188189409])) (.branch (.leaf [186719970,187317986,185805538]) (.leaf [183346915]))) (.branch (.branch (.leaf [186435300,189050596,186688228]) (.leaf [187057893,184752869])) (.branch (.leaf [186370790,185122534]) (.leaf [188469991])))) (.branch (.branch (.branch (.leaf [182900456]) (.leaf [187183849,187001577,186509033,183499497,188392169,188196585])) (.branch (.leaf [186909418,188005098,189279978]) (.leaf [188297963,181904107]))) (.branch (.branch (.leaf [182987500,182396652,188600044,181953260]) (.leaf [190082797,188542701])) (.branch (.leaf [185569006,185915118,188259054]) (.leaf [182995695,187479791,186719983,182949615,185842415,190003951]))))) (.branch (.branch (.branch (.branch (.leaf [188017392]) (.leaf [187710193,189100785,185858801])) (.branch (.leaf [186558194,183296754]) (.leaf [183016179,188749555,182426355,181854963,185069299,188221171]))) (.branch (.branch (.leaf [182462196]) (.leaf [188386037])) (.branch (.leaf [182836982]) (.leaf [188219127,183647991,189659895,183325431,182210295])))) (.branch (.branch (.branch (.leaf [183758584]) (.leaf [188049145,187520761,188746489])) (.branch (.leaf [181915386,182215418]) (.leaf [187685627,186351355,189281019]))) (.branch (.branch (.leaf []) (.leaf [188188413])) (.branch (.leaf [186921726,184831742,188721918,189202174,182864638,188295934,184159998,188452606]) (.leaf [183216895]))))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [183201536,184456960,182710016,189435648,188314368,183482112]) (.leaf [186376961,183957249])) (.branch (.leaf [182021890,188625666]) (.leaf [182724355,187580163]))) (.branch (.branch (.leaf [182377220,187522820]) (.leaf [189456133,186337029,186393349,188241669])) (.branch (.leaf [184845062,185370374,189182726,190070534,189088518]) (.leaf [189173511,188135175,185530119,183915271])))) (.branch (.branch (.branch (.leaf [184075016]) (.leaf [184992521,183431945])) (.branch (.leaf [184226570,182182666]) (.leaf [184195851,186516235,183806731]))) (.branch (.branch (.leaf [183392012,181871372,186458892]) (.leaf [182161165])) (.branch (.leaf [190112526]) (.leaf [183949071,188728079]))))) (.branch (.branch (.branch (.branch (.leaf [181992208,189130512,188266256,183774992,187290384,181825296]) (.leaf [186697489,184944401,186233617,188208913])) (.branch (.leaf [184924946,189398802,182006546]) (.leaf [189026067]))) (.branch (.branch (.leaf [187533076,189733652,188189460]) (.leaf [185592597,183679765,183192341,188871445,188278549])) (.branch (.leaf [182970134,185446166]) (.leaf [189454103,189418263,182825751])))) (.branch (.branch (.branch (.leaf [189587224]) (.leaf [183397145])) (.branch (.leaf [189473562,188797722]) (.leaf [189522715]))) (.branch (.branch (.leaf [182222620]) (.leaf [188068637,182428445,182165277])) (.branch (.leaf [186459934]) (.leaf [182118175])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [186824480,185946912,182018848,185911072,188463904]) (.leaf [])) (.branch (.leaf [183329570,183493410]) (.leaf [189399843]))) (.branch (.branch (.leaf [182882084,183494436]) (.leaf [184871717,187888421,182961957,187004709,188418853])) (.branch (.leaf []) (.leaf [188110631,183358247,182243111,184293159,188252967,188248871])))) (.branch (.branch (.branch (.leaf [186442536,183438120,186216232,188191528]) (.leaf [183523113,182407977])) (.branch (.leaf [189509418,188754730]) (.leaf [184031019,185725739,188648235,182972203]))) (.branch (.branch (.leaf [187273004,188641068,182130476,183795500,183296812]) (.leaf [187513645,184878893,187207469,181860141,188221229])) (.branch (.leaf [182943534]) (.leaf [187046703,188386095]))))) (.branch (.branch (.branch (.branch (.leaf [184642352]) (.leaf [188405553,185012017,183325489,182210353])) (.branch (.leaf [183983922,181964594,185350962,185514802]) (.leaf [187009843]))) (.branch (.branch (.leaf [185106228,187971380,188796724]) (.leaf [181855029,186189621,190054197])) (.branch (.leaf [182711094,182944566]) (.leaf [187503415,190010167,186238775,188289847])))) (.branch (.branch (.branch (.leaf []) (.leaf [185734969,189429561])) (.branch (.leaf [184994618,187891514]) (.leaf [183996219,185025339,188557115]))) (.branch (.branch (.leaf [185069372]) (.leaf [189529917])) (.branch (.leaf [183405374,184275774,189472574]) (.leaf [184740671]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [182753088,185524032,181858112]) (.leaf [183295809,188737345])) (.branch (.leaf [186029890,187757378,182928194,188975938,187628354,182022978]) (.leaf [188759875,183913283,185887555,182113091,183297859]))) (.branch (.branch (.leaf [186691396,188222276]) (.leaf [188354373])) (.branch (.leaf [185561926,182453062,188387142]) (.leaf [189221703,182950727,186022727])))) (.branch (.branch (.branch (.leaf [183733064,189094728,183326536,182211400]) (.leaf [188260169,185446217])) (.branch (.leaf [186490698,186484554,186564426,186227530,188202826,181825354]) (.leaf [188566347,188779339]))) (.branch (.branch (.leaf []) (.leaf [181911373])) (.branch (.leaf [188990286,188189518]) (.leaf [188972879,189682511,188883791,188314447,188203855]))))) (.branch (.branch (.branch (.branch (.leaf [186970960,182302544]) (.leaf [189966161,181939025])) (.branch (.leaf [186700626,188024658]) (.leaf [190020435,184686419]))) (.branch (.branch (.leaf [185522004]) (.leaf [187062101,189221717,185875285,182291285,185464661])) (.branch (.leaf [189688662,187926358]) (.leaf [190018391,185085783])))) (.branch (.branch (.branch (.leaf [182455128,190005080,182921048]) (.leaf [189045593,187956057])) (.branch (.leaf [187117402,186563418,185034586]) (.leaf [189095771,182270811,189676379]))) (.branch (.branch (.leaf [188483420]) (.leaf [187338589,189034333,186672989,188306269,188918621,189288285])) (.branch (.leaf [188624734]) (.leaf [183948127,189794143,182333279])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [189741920,184287072]) (.leaf [190060385,190060385,186892129,181826401])) (.branch (.leaf [187024226,185531234,184176482,182770530]) (.leaf [188748643,185473891]))) (.branch (.branch (.leaf [188707684]) (.leaf [187133797,182124389])) (.branch (.leaf [187580262,186668902,188642150,188297062]) (.leaf [189506407,183632743])))) (.branch (.branch (.branch (.leaf [187396968]) (.leaf [182716265,182565737])) (.branch (.leaf [186082154,189615978,190003050]) (.leaf []))) (.branch (.branch (.leaf [188405612,188201836,185857900]) (.leaf [182795117,188790637])) (.branch (.leaf [186679150,189751150,186010478,185068398,188557166]) (.leaf [184331119,182787951,189831023]))))) (.branch (.branch (.branch (.branch (.leaf [185276272,188192624]) (.leaf [188890993,189276017,182291313])) (.branch (.leaf [183374706,182598514,189658994,188833650]) (.leaf []))) (.branch (.branch (.leaf [189859700,187137908,188744564,183791476,187306868]) (.leaf [188327797])) (.branch (.leaf [189884278,188533622,182023030]) (.leaf [])))) (.branch (.branch (.branch (.leaf [186052472,183563128]) (.leaf [186132345,184479609,185479033,188887929,182833017,184159097])) (.branch (.leaf [187011962,188414842,185967482,181851002]) (.leaf [182259579,185643899]))) (.branch (.branch (.leaf [186019708,185243516,189578108]) (.leaf [182544253,188322685,188624765])) (.branch (.leaf [184533886,183535486]) (.leaf [188487551,183539583])))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [184578944]) (.leaf [184940417,189801345])) (.branch (.leaf [189219714,187768706,189744002]) (.leaf [182957955,185032579,182759299,185446275]))) (.branch (.branch (.leaf [182822788,183842692,187784068,185816964,181939076]) (.leaf [189590405,182844293,188704645,188449669])) (.branch (.leaf [187422598,183335814,186061702,188714886,183212934]) (.leaf [182956935,183955335,187797383,184344455,186682247,188310407,188657543,183479175])))) (.branch (.branch (.branch (.leaf [188068744,182409096,188308360]) (.leaf [187536265])) (.branch (.leaf []) (.leaf [182300555,190167947,189379467,187573131,183774091,187289483]))) (.branch (.branch (.leaf [188460940,190014348,188238732]) (.leaf [188652429,188359565,182005645])) (.branch (.leaf [185869198,183802766,183911310]) (.leaf [189499279,182988687,188554127,181867407]))))) (.branch (.branch (.branch (.branch (.leaf [185079696,188870544]) (.leaf [182178705])) (.branch (.leaf []) (.leaf [189905811,185570195]))) (.branch (.branch (.leaf [184140692,188441492,189670292]) (.leaf [186209173,189421461])) (.branch (.leaf [189964182]) (.leaf [])))) (.branch (.branch (.branch (.leaf [188283800,185828248]) (.leaf [184812441])) (.branch (.leaf [185430938,182877082,182961050,185447322]) (.leaf [182791067,184170395]))) (.branch (.branch (.leaf [186088348,187684764,188275612]) (.leaf [184330141,185856925,188749725,184741789,183665565])) (.branch (.leaf [188589982,189415326]) (.leaf [186932127,188329887,188636063])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [186181536,189203360,188754848,186297248,188272544]) (.leaf [185579425])) (.branch (.leaf [182596514,183694242,182579106,183421858]) (.leaf []))) (.branch (.branch (.leaf [181902244,187159460,186620836,182424484]) (.leaf [185039781,186455973,185805733])) (.branch (.leaf [189618086,186889126,190151590,187534246,182971302,184982438]) (.leaf [187630503,185904039])))) (.branch (.branch (.branch (.leaf [186642344,188557224]) (.leaf [188370857])) (.branch (.leaf [189245354,185897898]) (.leaf [187125675,182967211,186039211]))) (.branch (.branch (.leaf [183010220]) (.leaf [189124525,186941357,187580333,183785389,187300781])) (.branch (.leaf [186470318,187522990,188245934]) (.leaf [182016943,186213295,188188591]))))) (.branch (.branch (.branch (.branch (.leaf [187790256,187407280,188939184,188542896]) (.leaf [187728817,186187697,189259697,189626289,182943665])) (.branch (.leaf [189063090,188881842]) (.leaf [188220339]))) (.branch (.branch (.leaf [181971892,187203508]) (.leaf [187639733,182327221])) (.branch (.leaf [184356790,188448694]) (.leaf [184702903,184638391,188391351])))) (.branch (.branch (.branch (.leaf [184410040,185907128,185008056,188449720]) (.leaf [188818361,182307769,183404473])) (.branch (.leaf [188440506,183479226]) (.leaf [189854651,187858875,182194107]))) (.branch (.branch (.leaf [185923516]) (.leaf [187923389,186143677])) (.branch (.leaf [182687678,185886654,181939134]) (.leaf [187931583,185528255,182176703,188558271,188238783]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [186689472,189849536,188353472]) (.leaf [])) (.branch (.leaf [182949826,186021826]) (.leaf [188860355,182349763]))) (.branch (.branch (.leaf []) (.leaf [189575109,188763077,184272837])) (.branch (.leaf [187410374]) (.leaf [182331335,188068807,189266887,188660679,187523015])))) (.branch (.branch (.branch (.leaf [185527240,186620872,188606408,182982600,188734408]) (.leaf [185570249])) (.branch (.leaf [187078602,188202954,182110154]) (.leaf [189174731,186152907,186323915]))) (.branch (.branch (.leaf [190184396]) (.leaf [185534413])) (.branch (.leaf [187067342,184685518]) (.leaf [186459087,188275663]))))) (.branch (.branch (.branch (.branch (.leaf [185988048,187542480,188937168,182290384]) (.leaf [188110801,190125009,189415377])) (.branch (.leaf [185551826,188199890,188776402]) (.leaf [186349523,185711571,182954963,182298579]))) (.branch (.branch (.leaf [186763220,185264084,184926164,181907412,188209108]) (.leaf [188470229,189292501,181940181])) (.branch (.leaf [185251798,189634518]) (.leaf [183649239,190177239])))) (.branch (.branch (.branch (.leaf [184625112]) (.leaf [189918169,188020697])) (.branch (.leaf [183481306,189512666,188979162,182332378]) (.leaf [183415771]))) (.branch (.branch (.leaf [189090780]) (.leaf [189576157])) (.branch (.leaf [183421918,182738910,188366814,187640798,188378078,181867486]) (.leaf [188440543,188736479])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [185897952,189484000,182165472]) (.leaf [183248865,188245985])) (.branch (.leaf [190084066,188364770,186213346,188188642]) (.leaf [188010467,185930723]))) (.branch (.branch (.leaf [185087972,185938916,182961124,186033124,189284324]) (.leaf [188512229,185326565,188841957,182766565])) (.branch (.leaf [186576870,185149414]) (.leaf [183558119])))) (.branch (.branch (.branch (.leaf [182848488,188482536]) (.leaf [182848489])) (.branch (.leaf [188870634,184240106,187755498,188647402,189740010,183512042,183229418]) (.leaf [188326891,188191723]))) (.branch (.branch (.leaf [183353324,183586796,182471660,183676908,187628524,188214252,189275116]) (.leaf [185626605,188294125])) (.branch (.leaf [182031342,183347182]) (.leaf [187977711,189336559,188271599]))))) (.branch (.branch (.branch (.branch (.leaf [186449904,184696816]) (.leaf [184240113,188436465,190000113])) (.branch (.leaf [183927794,182301682,188449778]) (.leaf [187252723,183375859,182260723,185854963]))) (.branch (.branch (.leaf [183814132,184715252,185815028,183479284]) (.leaf [182550517,181875701,188496885,188705781,182195189,181850101,185065461])) (.branch (.leaf [183272438,184218614]) (.leaf [184321015,182283255,185476087])))) (.branch (.branch (.branch (.leaf [187148280,188990456,184272888]) (.leaf [186296313,187907065,183382009,188238841,189656057])) (.branch (.leaf []) (.leaf [186872827,184100859,184714235,185415675,185635835,188734459]))) (.branch (.branch (.leaf [182343676]) (.leaf [182110205])) (.branch (.leaf [187417598,181905406]) (.leaf [181905407,188308479])))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def l : lowValues 181825143 190213751=L := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def t : makeTrie 10 L=T := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hit0 : List ℕ := eval% hitsAt T 181825143 190213751 0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def eq0 : hitsAt T 181825143 190213751 0=hit0 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hit1 : List ℕ := eval% hitsAt T 181825143 190213751 1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def eq1 : hitsAt T 181825143 190213751 1=hit1 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hit2 : List ℕ := eval% hitsAt T 181825143 190213751 2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def eq2 : hitsAt T 181825143 190213751 2=hit2 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hit3 : List ℕ := eval% hitsAt T 181825143 190213751 3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def eq3 : hitsAt T 181825143 190213751 3=hit3 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hit4 : List ℕ := eval% hitsAt T 181825143 190213751 4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def eq4 : hitsAt T 181825143 190213751 4=hit4 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hit5 : List ℕ := eval% hitsAt T 181825143 190213751 5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def eq5 : hitsAt T 181825143 190213751 5=hit5 := by decide +kernel

private def H : List ℕ := [hit0,hit1,hit2,hit3,hit4,hit5].flatten
private theorem hit_eq : hits T 181825143 190213751=H := by
  unfold hits H
  rw [List.flatMap_def,show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.map_cons,List.map_nil,eq0,eq1,eq2,eq3,eq4,eq5]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def lowTally : tally 12 L=2945 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hitTally : tally 12 H=1 := by decide +kernel

set_option maxRecDepth 8000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  have numeric := page_result 181825143 190213751 2945 1 2944 L H T (by decide)
    l t hit_eq lowTally hitTally (by decide)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1
  refine (congrArg Finset.card ?_).trans numeric
  apply Finset.ext
  intro q
  simp only [mem_filter] <;> rfl

end Sparse148Arithmetic

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := Sparse148Arithmetic.answer
