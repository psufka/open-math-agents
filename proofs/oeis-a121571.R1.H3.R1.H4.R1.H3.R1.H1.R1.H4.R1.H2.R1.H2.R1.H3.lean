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
private def L : List ℕ := eval% lowValues 198602359 206990967
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def T : PointTrie := (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [205020160,201114624]) (.leaf [200924161,201466881,203005953,205181953,202907649,203039745,201918465,201119745,199646209])) (.branch (.leaf [200102914]) (.leaf [202376195,202631171,203720707,200488963,204782595,198724611]))) (.branch (.branch (.leaf [204929028,199379972,204218372,205531140]) (.leaf [206377989,200211461])) (.branch (.leaf [201365510,203734022,200898566,203019270]) (.leaf [206376967])))) (.branch (.branch (.branch (.leaf [201813000,202107912,202622984]) (.leaf [203709449,200172553,199438345,200235017,202565641,200344585])) (.branch (.leaf [203066378]) (.leaf [203195403,202099723,202859531,200080395,199603211]))) (.branch (.branch (.leaf [206821388,198611980]) (.leaf [204401677,200464397,203570189,198766605])) (.branch (.leaf []) (.leaf [203724815]))))) (.branch (.branch (.branch (.branch (.leaf [198941712,203776016]) (.leaf [201782289])) (.branch (.leaf [202981394,206721042]) (.leaf [199046163,199405587]))) (.branch (.branch (.leaf [206842900]) (.leaf [205100053])) (.branch (.leaf [204025878,199276566]) (.leaf [203443223,199655447,200506391,204558359])))) (.branch (.branch (.branch (.leaf [203928600,203367448]) (.leaf [198745113,201144345])) (.branch (.leaf [199776282,200471578]) (.leaf []))) (.branch (.branch (.leaf [201078812,205651996,206360604]) (.leaf [198994973,205594653])) (.branch (.leaf [200326174,199485470]) (.leaf [200726559,206268447,198857759])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [204184608,205506592,199650336]) (.leaf [203251745])) (.branch (.leaf [200292386,203111458,199896098,201783330]) (.leaf []))) (.branch (.branch (.leaf [204771364]) (.leaf [203553829,200919077,198748197,205854757,202488869])) (.branch (.leaf [200911910]) (.leaf [202725415,206009383,202653735,198809639,200222759,203758631])))) (.branch (.branch (.branch (.leaf [206365736,199452712]) (.leaf [203963433])) (.branch (.leaf [202053674,202711082,201679914,199406634,202244138]) (.leaf [201866283,203613227,200246315]))) (.branch (.branch (.leaf [199306284,203153452,204922924,199745580,198911020]) (.leaf [201605165,204613677])) (.branch (.leaf [203558958]) (.leaf [204642351,202456111,204726319,205070383]))))) (.branch (.branch (.branch (.branch (.leaf [201752624]) (.leaf [201152561,198659121])) (.branch (.leaf [204206130,200024114,200135730]) (.leaf [200267827,200490035,201317427,198757427,201793587]))) (.branch (.branch (.leaf [200300596,202560564,199646260]) (.leaf [199723061,205312053,198922293])) (.branch (.leaf [206140470]) (.leaf [199160887,205531191])))) (.branch (.branch (.branch (.leaf [203579448]) (.leaf [205833273])) (.branch (.leaf [201108538,206824506]) (.leaf [198978619,204889147,201119803]))) (.branch (.branch (.leaf [202352700,204796988,200482876,200102972,200344636]) (.leaf [204974141,198799421,198724669])) (.branch (.leaf [201386046,199513150,206371902]) (.leaf [198964287,206483519,199453759,198612031]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [198946880,200157248,203554880,206182464]) (.leaf [201798721,199925825])) (.branch (.leaf []) (.leaf [205399107,199056451,206897219]))) (.branch (.branch (.leaf [201470020,201866308,205612100,204763204,201427012]) (.leaf [203676741,204537925,199302213,206260293])) (.branch (.leaf [199772230,202084422,202457158]) (.leaf [205589575,206850119,202671175,198766663])))) (.branch (.branch (.branch (.leaf [202265672,206806088]) (.leaf [200874057,200351817,200627273,203769929])) (.branch (.leaf []) (.leaf [199340107,203825227,202800203]))) (.branch (.branch (.leaf []) (.leaf [200462413,200102989,199734349])) (.branch (.leaf [199137358,206740558,205567054,200817742,199809102]) (.leaf [199694415]))))) (.branch (.branch (.branch (.branch (.leaf [202911824]) (.leaf [205408337])) (.branch (.leaf [199803986,202589266,201816146,201120850,198647890,198857810]) (.leaf [205922387,201492563,204033107,204480595,199731283,200476755,200104019]))) (.branch (.branch (.leaf [201981012,200062036,198725716,204453972]) (.leaf [199339093,200988757,202549333])) (.branch (.leaf [206695510,205939798,203632726]) (.leaf [206770263,200478807,202700887])))) (.branch (.branch (.branch (.leaf [205236312,205165656,199658584]) (.leaf [199024729])) (.branch (.leaf [202276954,206879834]) (.leaf [204731483,199236699,203096155,205700187]))) (.branch (.branch (.leaf [200597596,202441820,201783388]) (.leaf [204629085])) (.branch (.leaf [199834718,200047710,202998878,198767710]) (.leaf [205193311,201763935,204759135,205103199,198911071])))))) (.branch (.branch (.branch (.branch (.branch (.leaf []) (.leaf [205212769,204450913,204924001,205268065])) (.branch (.leaf []) (.leaf [199863395,201787491,198748259,198961251]))) (.branch (.branch (.leaf [201113700,206255204,203765860,200677476,199852132,199679076,202244196]) (.leaf [202945637])) (.branch (.leaf [199827558,200971366,199843942,204770406]) (.leaf [199309415,205564007,204713063])))) (.branch (.branch (.branch (.leaf [200701032,204239976,204234856,199252072]) (.leaf [199552105,203877481,204092521,205728873,198765673,204726377,205070441])) (.branch (.leaf [205322346,199000170]) (.leaf [205986923,204602475,203334763,198808683]))) (.branch (.branch (.leaf [205376620,201379948,202667116,204095596,199346284,200377452]) (.leaf [205653101,200760429])) (.branch (.leaf [200542318,199646318]) (.leaf [202811503,198644847]))))) (.branch (.branch (.branch (.branch (.leaf [203181168,202248304]) (.leaf [202551409,203244657,198809713,205531249])) (.branch (.leaf [206027890]) (.leaf [203529331,201784435]))) (.branch (.branch (.leaf [202024052,202596468,200465524]) (.leaf [201548917,206275701,202539125])) (.branch (.leaf [200344694]) (.leaf [202287223])))) (.branch (.branch (.branch (.leaf []) (.leaf [200937593,202708089,199647353,198612089])) (.branch (.leaf [205416570,200730746,202650746]) (.leaf [200883323,206826619,203308155,202245243,204011643,199262331]))) (.branch (.branch (.leaf [206891132]) (.leaf [200292477])) (.branch (.leaf [203924606]) (.leaf [206637183,202193023,201937023,204217471])))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [203298944,206816384,198988928,205258880,204727424,205071488]) (.leaf [198997121,205311105,199797889,200316033])) (.branch (.leaf [198890626]) (.leaf [205894787,200950915]))) (.branch (.branch (.leaf [204417156,201103492,199774340,199055492]) (.leaf [206794885,206928005,206273669,203157637,199647365])) (.branch (.leaf [204224646,204778630,202934406]) (.leaf [204017799,204454023])))) (.branch (.branch (.branch (.leaf [201992328,199687304,201914504,205532296]) (.leaf [201863305])) (.branch (.leaf [200224906,202518666,205300874,204247178,206373002]) (.leaf [199839883,200583307,204189835]))) (.branch (.branch (.leaf [205480076,200080524,198857868,200208524]) (.leaf [198666381,203979917,200345741])) (.branch (.leaf [202939534,203084942,201696398]) (.leaf [201700495,200767631,198943887]))))) (.branch (.branch (.branch (.branch (.leaf [199765136,203566224,198613136,200710288,200232080]) (.leaf [206193809,205591697,206742673,199108753])) (.branch (.leaf [204574866,206698642,200552594]) (.leaf [205164691,198695059,203196563]))) (.branch (.branch (.leaf [199555220,204916884,201984148,206441620,198604948]) (.leaf [205279381,199312533])) (.branch (.leaf [198888598,199930006]) (.leaf [202969239,199995543])))) (.branch (.branch (.branch (.leaf [200497304,203126936,206531736,201779352]) (.leaf [199298201,199821465,206487705,198911129])) (.branch (.leaf []) (.leaf [204575899,204987547]))) (.branch (.branch (.leaf [204987548]) (.leaf [203238557,203052189])) (.branch (.leaf [198804638,199784606]) (.leaf [200941727,203839647])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [199803040,202824864]) (.leaf [202727585,204228769,200468641])) (.branch (.leaf [201486498]) (.leaf [205835427,198858915,206357667]))) (.branch (.branch (.leaf [204735652,203962532]) (.leaf [204818597,201679013])) (.branch (.leaf [199357606,203146406]) (.leaf [204166311,203651239,204229799])))) (.branch (.branch (.branch (.leaf [199041192,202634408]) (.leaf [200671401,198621353,201256105])) (.branch (.leaf [201063594]) (.leaf [202577067]))) (.branch (.branch (.leaf [201488556]) (.leaf [200471725])) (.branch (.leaf [204777646,199093422,204011694,199262382,203755694]) (.leaf [199741615]))))) (.branch (.branch (.branch (.branch (.leaf [199085232,199502000,200961200,198912176]) (.leaf [206180529])) (.branch (.leaf [206255282,200719538]) (.leaf [201298099,203985075,202644659]))) (.branch (.branch (.leaf [199188660,198655156]) (.leaf [201984181,205756597])) (.branch (.leaf [199477430]) (.leaf [204486839,202556599,199918775])))) (.branch (.branch (.branch (.leaf [203622584,201002168,199135416,202756280]) (.leaf [206878905,204651705])) (.branch (.leaf [205194426,206716090,201417914,206538938,203774138]) (.leaf [206494907,206481595]))) (.branch (.branch (.leaf [205199548,205146300,206437564]) (.leaf [198658237,199685309,203264189])) (.branch (.leaf [198857918,200175806]) (.leaf [200724671,204006591,205606079,200208575]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [199791808]) (.leaf [199734465,204454081])) (.branch (.leaf []) (.leaf [200232131]))) (.branch (.branch (.leaf [204118212]) (.leaf [201671877])) (.branch (.leaf [203973830]) (.leaf [203277511,204704967,201690311])))) (.branch (.branch (.branch (.leaf [204314824]) (.leaf [204295369])) (.branch (.leaf [202972362]) (.leaf [199388363,201423051,201779403]))) (.branch (.branch (.leaf [203106508,204011724,204816588,204950732,206256332,202565836]) (.leaf [201971917,203649229,202152141])) (.branch (.leaf [199666894,200036558,200815822]) (.leaf [203807951,205392079,203083983]))))) (.branch (.branch (.branch (.branch (.leaf [203226320,204775632,199931088]) (.leaf [200335569])) (.branch (.leaf [206960850]) (.leaf [203796691,198653139]))) (.branch (.branch (.leaf [198688980,200468692]) (.leaf [205657301,206983381,202612949,199455957])) (.branch (.leaf [200472790,206357718]) (.leaf [])))) (.branch (.branch (.branch (.leaf [202675416,204455128]) (.leaf [204388569,205769945,206292185])) (.branch (.leaf [202177754,200280282,205095130,205439194]) (.leaf [199654619,200058075]))) (.branch (.branch (.leaf [205445340,204019932,203781340]) (.leaf [206355677,203218141,203723997])) (.branch (.leaf [205798622,204683486,204044510,199295198]) (.leaf [200015071])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [204623072,204209376,199460064,205594848]) (.leaf [204997857,206678241,203755745,206876897])) (.branch (.leaf [206614754,199475426,202876130,204618978,203329762,205900002]) (.leaf [199714019,202683619]))) (.branch (.branch (.leaf [200322276]) (.leaf [201143525])) (.branch (.leaf []) (.leaf [203143399,200713447])))) (.branch (.branch (.branch (.leaf [205136104,202941672,204011752,199262440]) (.leaf [199478505])) (.branch (.leaf [198980842,202717418,199503082]) (.leaf [201022699]))) (.branch (.branch (.leaf [206335212,202940652,201930988]) (.leaf [200739053,201298157])) (.branch (.leaf []) (.leaf [203383023,201957615,200241391]))))) (.branch (.branch (.branch (.branch (.leaf [198690032,206274800]) (.leaf [200406257,202506481])) (.branch (.leaf [205151474]) (.leaf [204868851,200264947]))) (.branch (.branch (.leaf [206664948]) (.leaf [205648117,200429813])) (.branch (.leaf [205426934,204269814,201381110]) (.leaf [200364279,205712631,204298487,199463159])))) (.branch (.branch (.branch (.leaf [203982072,201389304,198985976,199405816]) (.leaf [206716153,199961849,206587129,200208633])) (.branch (.leaf [198911226,198605050,206543098]) (.leaf [201812219]))) (.branch (.branch (.leaf [200998140,200679676]) (.leaf [199226621,201977085,201170173,200232189])) (.branch (.leaf [205515006,200153342]) (.leaf [203676927,203231487,204875007,199839999,198775039,204012799,199263487]))))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [204311808,199414016]) (.leaf [200241409])) (.branch (.leaf [203786498,199027970]) (.leaf [198811907,203683075,204428547,201913603]))) (.branch (.branch (.leaf [203260164,198862084,202145028,200501508]) (.leaf [205527301,201442565,200017157,201779461])) (.branch (.leaf [198613254,200666374,206390534,204214534]) (.leaf [])))) (.branch (.branch (.branch (.leaf [200269064,198884616,206555400,203153672]) (.leaf [199658761,204285193,198817033,204724489])) (.branch (.leaf [204617994,204770570,199279882,199263498]) (.leaf [201201931]))) (.branch (.branch (.leaf [202608908,199560460,199510284]) (.leaf [202701069,204774669,199452941])) (.branch (.leaf [200468750]) (.leaf [198935823,199574799,202346767]))))) (.branch (.branch (.branch (.branch (.leaf [200081680,201329936,206914832,200209680,206357776]) (.leaf [204798225,199951633,206870801,203788561,206369041])) (.branch (.leaf [200467730,202812690,206286098]) (.leaf [199092499,201900307,203953427,202513683]))) (.branch (.branch (.leaf [200070420,200233236,202456340,206876948]) (.leaf [202761493])) (.branch (.leaf [200167702]) (.leaf [202044695,202550551,203562263])))) (.branch (.branch (.branch (.leaf [203730200]) (.leaf [199926041])) (.branch (.leaf []) (.leaf [201371931,199993627,203829531,203755803]))) (.branch (.branch (.leaf [202222876,204043548,202662172,201780508]) (.leaf [201760029])) (.branch (.leaf [201593118,201833758]) (.leaf [202505503,201177375])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [200160544,201120032]) (.leaf [203503905,198782241,200103201])) (.branch (.leaf [203632930,198724898]) (.leaf [204351779]))) (.branch (.branch (.leaf [200935716,202393892,204987684,205331748]) (.leaf [206782757,206246181,201924901,200469797])) (.branch (.leaf [200017190,199998758,202294566]) (.leaf [205191463,206358823])))) (.branch (.branch (.branch (.leaf [200872232]) (.leaf [200413481,199907625])) (.branch (.leaf [205051178,205428010,204713258]) (.leaf [205397291,205796651,198824235,204776747,205120811,199252267,203959595]))) (.branch (.branch (.leaf [204380460,200335660,205792556,198766892,201676076]) (.leaf [206985517,203002157,198709549,204201261])) (.branch (.leaf [201870638,202573102]) (.leaf [205889839,201439535]))))) (.branch (.branch (.branch (.branch (.leaf [198694192,203010352,199093552,200040752,199696688,206272816]) (.leaf [203642161,205744433,200606001])) (.branch (.leaf [200282418,204157234,204822834,200721714,203756850]) (.leaf [205581619]))) (.branch (.branch (.leaf [199186740,198873396]) (.leaf [])) (.branch (.leaf [202331446,199511350,199737654]) (.leaf [205480247,206399799,203044151])))) (.branch (.branch (.branch (.leaf [205334840,203044152,203471160,200395064,202539320]) (.leaf [200255801,203622713,201665849,204214585])) (.branch (.leaf [200649018]) (.leaf [204813627,205026619,198662459,198651195]))) (.branch (.branch (.leaf [206742844]) (.leaf [205953341,206297405,202650941])) (.branch (.leaf [203734334,202552638]) (.leaf [206860607,200074559]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [206884160,206766400,201840960]) (.leaf [201549121,199808321,201305409,204831041,201783617])) (.branch (.leaf [200873282,199370050,205602114]) (.leaf [203597123,201707843]))) (.branch (.branch (.leaf [199420228,200691012,206909764]) (.leaf [203295045,200063301,206758213,204403013,199312709])) (.branch (.leaf [203982150,201422150]) (.leaf [202983751,199119175,206255431])))) (.branch (.branch (.branch (.leaf [205211976,202301768]) (.leaf [200269129,202244425])) (.branch (.leaf [201525578,201571658]) (.leaf [199558475]))) (.branch (.branch (.leaf [206060876]) (.leaf [199839053,204783949,205128013])) (.branch (.leaf [202751310,202964302,204592462,198908238,204190030,204726606,205070670,206877006]) (.leaf [204680527,205273423,206740815,202657103]))))) (.branch (.branch (.branch (.branch (.leaf [199242064]) (.leaf [206719313,202722641])) (.branch (.leaf [204456274,203030866,202561874,199703890]) (.leaf [204098899,204704083,206643539,200710483,199646547]))) (.branch (.branch (.leaf [206521684,206543188,201793876,199172436,206599508,202768724]) (.leaf [205588821])) (.branch (.leaf [203731286,205380950,201965910,199396694,200057174,205531478]) (.leaf [203669847,200920407])))) (.branch (.branch (.branch (.leaf [204724568]) (.leaf [202100057,203771225,204380505,199631193,199896409])) (.branch (.leaf [201535834,202329434,200402266]) (.leaf [206251355,198961499,200344923]))) (.branch (.branch (.leaf []) (.leaf [201993565,203466077,198669661,206493021,200468829])) (.branch (.leaf [206009694,203923806,201225566,206448990,198612318,203959646]) (.leaf [201618783,200208735,201676127])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [205185376,200084832,198830432]) (.leaf [])) (.branch (.leaf [202790242,202379618,199886178,199650658]) (.leaf [199745891]))) (.branch (.branch (.leaf [204940644,200810852,201023844,206243172,202371428]) (.leaf [206281061,202740069,204307813,206878053])) (.branch (.leaf [204622182]) (.leaf [205272423,205616487])))) (.branch (.branch (.branch (.leaf [205760872,205699432,206355816,201433448]) (.leaf [206075241,202763625,202889577,198648169,198861161,204247401,206266729])) (.branch (.leaf [202040682,202587498,200577386,200828266,198872426]) (.leaf [201570667,204412267]))) (.branch (.branch (.leaf [202832236,200192364]) (.leaf [202640749,200138093,198712685])) (.branch (.leaf [200600942]) (.leaf [206077295,198665583,202937711]))))) (.branch (.branch (.branch (.branch (.leaf [204635504,198915440]) (.leaf [204310897,205314417,205658481,204791153,198858097])) (.branch (.leaf [200009074,203285874]) (.leaf [202269043,204214643]))) (.branch (.branch (.leaf [200890740]) (.leaf [200131957,201553269,203885941,206385525])) (.branch (.leaf [200234358,200536438,202148214]) (.leaf [199252343,199158135,206271863])))) (.branch (.branch (.branch (.leaf [200068472]) (.leaf [202788217,202882425,206119289])) (.branch (.leaf [199323002,203000186]) (.leaf [203783547,201994619,203578747]))) (.branch (.branch (.leaf [203135356,204715388]) (.leaf [200592765,203016573,198968701])) (.branch (.leaf [199279998,200932734,206481790,198911358]) (.leaf [203296127,200837503,201889151,203735423,206437759])))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf []) (.leaf [200341889,206799233,199200129,206726529])) (.branch (.leaf [202831234]) (.leaf [203595139,204504451]))) (.branch (.branch (.leaf [204197252,199734660]) (.leaf [199449989,200818053])) (.branch (.leaf []) (.leaf [198660487,206287239,202349959])))) (.branch (.branch (.branch (.leaf [201799048,204773768]) (.leaf [203188617,201763209,203379081,200782217])) (.branch (.leaf [199403914,204215690,201910666]) (.leaf [204055947,203251083]))) (.branch (.branch (.leaf [204124556,204832140,205176204,204720524,206368140]) (.leaf [199910797,199259533])) (.branch (.leaf [200227214,201721230,203992462]) (.leaf [199121295,201708943,203149711]))))) (.branch (.branch (.branch (.branch (.leaf [206538128,206751120,200954256,204157328,199567760]) (.leaf [200466833,204167569,201873809,199752081])) (.branch (.leaf [202392978,203561362]) (.leaf [203949459,199447955,203711891]))) (.branch (.branch (.leaf [201603476,199080340,199445908,205637012]) (.leaf [198968725,203425173,201852309,200426901,205681045,206599573])) (.branch (.leaf [206666134,202216854,206555542]) (.leaf [199457175])))) (.branch (.branch (.branch (.leaf [206194072,206538136,203959704]) (.leaf [200450457,201676185])) (.branch (.leaf [201787802,198977946,199754138,199417242,202546586]) (.leaf [204410267,199852443]))) (.branch (.branch (.leaf [198717852]) (.leaf [])) (.branch (.leaf [202677662]) (.leaf [200694175,200343967,198667679,202658207])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [200457632,201214368,206892448,202974624,199922080,203724192]) (.leaf [205952417,204807585,199499169])) (.branch (.leaf [202925474,200000930,202569122]) (.leaf [202612131,205159843,205503907,204273059,199523747]))) (.branch (.branch (.leaf [199018916,200881572,202105252,199780772]) (.leaf [200966565,201812389,201888165,199614885,204511653])) (.branch (.leaf [199013798,206721446,204454310]) (.leaf [])))) (.branch (.branch (.branch (.leaf [205789608,200079784]) (.leaf [198741417,202462633])) (.branch (.leaf [205728170,203302314,204062122,199312810,204785066,206271914]) (.leaf [205401515,205964715]))) (.branch (.branch (.leaf [201342380,202618284]) (.leaf [])) (.branch (.leaf [206379438]) (.leaf [198963631,199464367,203960751]))))) (.branch (.branch (.branch (.branch (.leaf [201609648,200778160,204197296,201677232]) (.leaf [201045425,203673009,200309169,203824561,204037553,202923441,199736753])) (.branch (.leaf [205753778]) (.leaf [199693747,198753715]))) (.branch (.branch (.leaf [204223924,201630132,200469940,203572660]) (.leaf [201477557,200523189,200717749,202569141])) (.branch (.leaf [202028470,206878134,205777334,205405622,205749686,202467766,198650294]) (.leaf [203841975])))) (.branch (.branch (.branch (.leaf [200120760,200493496,201281976]) (.leaf [203641273,201696697,198981049,200265145,202551737])) (.branch (.leaf [200164794,198886842]) (.leaf [199074235,200325563,200259003,199406011]))) (.branch (.branch (.leaf [204222908,205238716,200489404,199016892]) (.leaf [198831549,201910717])) (.branch (.leaf [206378430,206210494,201503166]) (.leaf [205000127,206336447,200282559]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [199318976,202040768]) (.leaf [200485313])) (.branch (.leaf [200528322,200692162,201131458]) (.leaf [201023939,200114627]))) (.branch (.branch (.leaf [198928836,198736324]) (.leaf [200077765])) (.branch (.leaf [205308358,199291334,199667142]) (.leaf [200695239,203413959,202366407,206013895,203650503,203705799,201829831])))) (.branch (.branch (.branch (.leaf [200378824,198953416]) (.leaf [205042121,200730057,205598153])) (.branch (.leaf []) (.leaf [206619083]))) (.branch (.branch (.leaf [202887628,199506380,199719372,204069324,199320012]) (.leaf [201435597,204011981,199262669,201419213])) (.branch (.leaf [200026574,201858510,200138190,198778318,206252494]) (.leaf []))))) (.branch (.branch (.branch (.branch (.leaf [205508048,201077200,199651792,200519120,199453136]) (.leaf [201459153,200536529])) (.branch (.leaf [204741074,199523794,206408146]) (.leaf [203108819,200503763,199344595,202954195,199748051]))) (.branch (.leaf []) (.branch (.leaf [204017110]) (.leaf [199478743,206387671,202456535])))) (.branch (.branch (.branch (.leaf [203539928,198661592,200467928]) (.leaf [206174681,203006425,201945561])) (.branch (.leaf [202621402,198717914,206304730]) (.leaf [199613915,202563035]))) (.branch (.branch (.leaf [205032924,206297564,206469596]) (.leaf [202606045,200266205,203806173,199649757,200054237])) (.branch (.leaf [200208862]) (.leaf [199939551,206746079])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [200556000,203790816,206489056]) (.leaf [200410593,199796193,202406369,200289761,206445025])) (.branch (.leaf [206326242,201695714,200232418]) (.leaf [203247075,200074723,201795043,201120227]))) (.branch (.branch (.leaf [206952932,202203620,204583396,204559844,200103396,206271972]) (.leaf [201186789,198725093])) (.branch (.leaf [205892070,201506278,199590374,204557798,199808486,204888550,205232614,199741926]) (.leaf [205239783,199570919])))) (.branch (.branch (.branch (.leaf [199484904,202556904,202769896]) (.leaf [205085161,204486121,201837033])) (.branch (.leaf [204939754,202936810,201779690]) (.leaf [199576043,206834155,199808491,202255851]))) (.branch (.branch (.leaf [205113836]) (.leaf [204509677,201943533])) (.branch (.leaf [205693422,202574318]) (.leaf [206148079,198738415,204982767,202108399,198767087]))))) (.branch (.branch (.branch (.branch (.leaf [200543728,205921776,204599792,199850480,204738032,205082096]) (.leaf [205142513,202794481,204027377])) (.branch (.leaf [200526322]) (.leaf [200930803,202027507,201728499,200506867,203166195,200468979]))) (.branch (.branch (.leaf [201220596,201433588,206415348]) (.leaf [206056949,203149813,199218677,199657973,206358005])) (.branch (.leaf [198825462,199038454,198774262]) (.leaf [200754679,201910775])))) (.branch (.branch (.branch (.leaf [206563832,206620152,205542904]) (.leaf [206386681,203173369])) (.branch (.leaf [202156538,201238010,200479226]) (.leaf [200778235,204887547,200221179,206273019]))) (.branch (.branch (.leaf [198822396,198842876]) (.leaf [199917053,200356349])) (.branch (.leaf [204746238]) (.leaf [203813375,199661055])))))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [198867456,199080448,204854784,198623744,203756032,201419264]) (.leaf [204720641,200796673,206252545])) (.branch (.leaf [200563202,203731458]) (.leaf [202325507]))) (.branch (.branch (.leaf [206491140,206449156,199938564,201783812]) (.leaf [204207621,202867205,200820229])) (.branch (.leaf [198603270,198884870]) (.leaf [203178503])))) (.branch (.branch (.branch (.leaf [201418248]) (.leaf [201253385,199788041,204328457,199020041])) (.branch (.leaf [203159050,203409930,202044938,203642378,203148810]) (.leaf [204117515,199368203]))) (.branch (.branch (.leaf [201014796,202948108,202244620]) (.leaf [203328013,202367501])) (.branch (.leaf [205133326,206903822,201911822]) (.leaf [204770831]))))) (.branch (.branch (.branch (.branch (.leaf [200202768,206927376,200054288]) (.leaf [201207313,204726801,205070865])) (.branch (.leaf [205810194,206154258]) (.leaf [199561747,204104211,198869523,204716563,206365203]))) (.branch (.branch (.leaf [199255572]) (.leaf [205987349])) (.branch (.leaf [201056790,199073302,199646742]) (.leaf [206696983,205479447,200730135])))) (.branch (.branch (.branch (.leaf [206945816,203017752]) (.leaf [204301849,202585625,205531673,203558425])) (.branch (.leaf [206629402,203836954,206615066]) (.leaf [206567963,205186587,203761179,201901595,199921179]))) (.branch (.branch (.leaf [200314396]) (.leaf [199413277])) (.branch (.leaf [200345118]) (.leaf [202245663,200304159,205806111,206177823,201428511])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [200337952,198922784]) (.leaf [202542625,198612513])) (.branch (.leaf [204297762,198860322,204445218,199695906]) (.leaf [203583011,204343843,202362403]))) (.branch (.branch (.leaf []) (.leaf [202256933])) (.branch (.leaf [202654246]) (.leaf [200291879,206779943,199747111,199960103])))) (.branch (.branch (.branch (.leaf [202228264,201526824,201676328,204844584,205188648,201885224]) (.leaf [206770729,198704681,199817769])) (.branch (.leaf [200759850]) (.leaf []))) (.branch (.branch (.leaf [206244396,201699884,203160108]) (.leaf [198902317,199764525,205614637])) (.branch (.leaf [203175470,204475950,198731310]) (.leaf [200442415,200445487,200658479]))))) (.branch (.branch (.branch (.branch (.leaf [199123504,203766320,202374704,205649456,201452080,202568240]) (.leaf [200574513,202632753,206285361])) (.branch (.leaf [206302770,204330546,202020402,198712882,198925874,201616946,206934578,199460402]) (.leaf [205789747,200642099,206450227,206463539,206877235]))) (.branch (.branch (.leaf [203903540,200190516,202398260,203247156,198858292]) (.leaf [205000245,202280501,205515317,204690997,199941685,200462901,204265013])) (.branch (.leaf [202135094,199423542]) (.leaf [201202231,200933943,200665655,204193335])))) (.branch (.branch (.branch (.leaf [198730296,199733816]) (.leaf [200047161,202463801])) (.branch (.leaf [206763578,201419322]) (.leaf [202983995,206252603]))) (.branch (.branch (.leaf [203945532,200115772,200713788]) (.leaf [201936445,199932477,198647357])) (.branch (.leaf [205602366,201910846,204616254,203861566]) (.leaf [201741887,202212927]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [204090944,199982656,200087104,202548800]) (.leaf [200507969,198911553])) (.branch (.leaf [199994946,200251970,204770882]) (.leaf []))) (.branch (.branch (.leaf [200869444,204489284,205597252]) (.leaf [200071749,202634821,198958661,199171653,201127493])) (.branch (.leaf [202990150,200887878,200110662,206365254]) (.leaf [200010311,205441607,198732359])))) (.branch (.branch (.branch (.leaf [200794696,206271048,200902216,204465736]) (.leaf [199514697,203402825])) (.branch (.leaf [200574538,205223498,200911434,206791242,200054346]) (.leaf [198976075]))) (.branch (.branch (.leaf [200761932,203558476]) (.leaf [206382669])) (.branch (.leaf [202181198]) (.leaf []))))) (.branch (.branch (.branch (.branch (.leaf [201255504,200548944]) (.leaf [198774353,201420369])) (.branch (.leaf [204414546,203705938,205413970,199679570,205921874,202458706,202579538,206253650]) (.leaf [198690387,201616979,204221011]))) (.branch (.branch (.leaf [199060052,199605844,201937492]) (.leaf [203737685,204189269,206640725,199730773])) (.branch (.leaf [201227862,199566934,202801750]) (.leaf [204369495,198764119,199421527,200964695,199539287,204272215])))) (.branch (.branch (.branch (.leaf [201172568,199029336,204214872]) (.leaf [201542233])) (.branch (.leaf [205874778,204010074]) (.leaf [205362779,201147995,201726555]))) (.branch (.leaf []) (.branch (.leaf []) (.leaf [200464991])))))) (.branch (.branch (.branch (.branch (.branch (.leaf []) (.leaf [200055393])) (.branch (.leaf [203017826]) (.leaf [205823587,198981219,204442211]))) (.branch (.branch (.leaf [204701284,199646820]) (.leaf [204173925,199424613])) (.branch (.leaf [205159014,205608550,201791078]) (.leaf [198717031,206485095])))) (.branch (.branch (.branch (.leaf [206256744,204435048,202279528,206441064]) (.leaf [203614825,204454505])) (.branch (.leaf [205537898]) (.leaf [201301611,199441003,199733867]))) (.branch (.branch (.leaf [199849580,205186668]) (.leaf [200097389,201611885,202903149,199737965])) (.branch (.leaf [202251886]) (.leaf [199415407,198834799,204023407,199274095]))))) (.branch (.branch (.branch (.branch (.leaf [198647408]) (.leaf [198648433,204760689,206982769,202933873])) (.branch (.leaf [204803698]) (.leaf [204734067,205078131,202548851]))) (.branch (.branch (.leaf [204968564]) (.leaf [202072693,201473653,198654581])) (.branch (.leaf [200370806,206398070]) (.leaf [204733047])))) (.branch (.branch (.branch (.leaf [202875512,206562936,199272056,199654008]) (.leaf [201563769])) (.branch (.leaf [200580730,201502330,204554874,204767866,200387194,200394362]) (.leaf [206484091,199601787,204802683,205538939]))) (.branch (.branch (.leaf [204017276,203591292,204770940]) (.leaf [199101053,201733757,203959933])) (.branch (.leaf [202492542,203756158,201676414]) (.leaf [204011135,206507647])))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [203336320,204572288,200220288,200352384,206365312]) (.leaf [205233793])) (.branch (.leaf [198908546,201250434,201941634,203229826]) (.leaf [198619779]))) (.branch (.branch (.leaf [199804548,200243844]) (.leaf [205818501,199799429,202559109])) (.branch (.leaf [204038790,203558534]) (.leaf [200179335])))) (.branch (.branch (.branch (.leaf [201705096]) (.leaf [199171721,202881673,205953673,203727497])) (.branch (.leaf [200349322,204120714,202670730]) (.leaf [205779595,200630923]))) (.branch (.branch (.leaf [202226316,201791116]) (.leaf [203604621,206588557,201534093,201126541,206519949])) (.branch (.leaf [204715662]) (.leaf [198983311,203034255,199254671]))))) (.branch (.branch (.branch (.branch (.leaf [206744208,205891216,204012176,199262864]) (.leaf [205095569,203145873])) (.branch (.leaf [200465042]) (.leaf [200002195,204771987]))) (.branch (.branch (.leaf [203466388,206900884]) (.leaf [206754453,205987477,205884053,199188117,204617365,200480405])) (.branch (.leaf [199013014,204505750,204320406,198865558]) (.leaf [202222231,206369431,206366359,199646871])))) (.branch (.branch (.branch (.leaf [203917976]) (.leaf [200197785])) (.branch (.leaf []) (.leaf [199766683,204209819]))) (.branch (.branch (.leaf [206015132,202541724]) (.leaf [200536733,199931549,203559581])) (.branch (.leaf []) (.leaf [199025311,206533279])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [204897952,204526240,204547744,198680224,200730272]) (.leaf [205823649,199363233,199576225,202264225,202653345,200209057])) (.branch (.leaf [205682338,201292450,198845090,203767458,199918242]) (.leaf [206063267,202581667,198918819]))) (.branch (.branch (.leaf [199409316,202933924]) (.leaf [200535717,202746533,200232613,199733925])) (.branch (.leaf [203950758,206065318,201316006,206322342]) (.leaf [204129959,199380647])))) (.branch (.branch (.branch (.leaf [205358760,202649256]) (.leaf [])) (.branch (.leaf [206380714,198647466]) (.leaf [201788075]))) (.branch (.branch (.leaf [205640364,206621356]) (.leaf [204648109,201779885,202548909])) (.branch (.leaf [202863278]) (.leaf [203635375]))))) (.branch (.branch (.branch (.branch (.leaf [204726960]) (.leaf [199265969])) (.branch (.leaf [202172082,204192434]) (.leaf []))) (.branch (.branch (.leaf [205296308,206101172]) (.leaf [200752821])) (.branch (.leaf [202585782,200332982,200545974,200469174]) (.leaf [202262199,199076535,201552567,198610615,200712887,202565303])))) (.branch (.branch (.branch (.leaf [200326840,206358200]) (.leaf [201961145,199456441])) (.branch (.leaf [203524794]) (.leaf [200423099,204065467]))) (.branch (.branch (.leaf [205778620,202757820,200350396,201781948,205678268,199734972]) (.leaf [])) (.branch (.leaf [202553022]) (.leaf []))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [204893888,202459840]) (.leaf [198648513])) (.branch (.leaf [200497858]) (.leaf [203833027,202664643,203756227]))) (.branch (.branch (.leaf [206239428,204839620,200662724,201897668,202549956,203145924]) (.leaf [])) (.branch (.leaf []) (.leaf [205427399,199679687])))) (.branch (.branch (.branch (.leaf [203143880,206329544]) (.leaf [199844553,206272201])) (.branch (.leaf [199687882]) (.leaf [203137739,206501579,204461771,205594315]))) (.branch (.branch (.leaf [203623116,202522316,198724300,206457548,201123532,200465100]) (.leaf [200586957,200106701])) (.branch (.leaf [199878350,203011790,198728398]) (.leaf [206125775,206475983]))))) (.branch (.branch (.branch (.branch (.leaf [203908816,200635088,203842256]) (.leaf [199754449,199646929])) (.branch (.leaf [204393170]) (.leaf [206612179,202109651]))) (.branch (.branch (.leaf [199422676,202966740,204203732]) (.leaf [206888661,199918293])) (.branch (.leaf [203131606]) (.leaf [205069015,202974935])))) (.branch (.branch (.branch (.leaf [199421656,198770392]) (.leaf [199896793,205809369,200724185])) (.branch (.leaf [203874010]) (.leaf [199648987,201968347]))) (.branch (.branch (.leaf [201911004]) (.leaf [])) (.branch (.leaf [202933982]) (.leaf [])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [203184864]) (.leaf [])) (.branch (.leaf [206818018,206484194]) (.leaf [206440163,200466147]))) (.branch (.branch (.leaf [204988132]) (.leaf [204638949])) (.branch (.leaf [205816550,202355430]) (.leaf [206386919,206188263])))) (.branch (.branch (.branch (.leaf [206268136,199737064,199647976]) (.leaf [200807145])) (.branch (.leaf [203621098,202565354]) (.leaf [206601963,198613739,198732523]))) (.branch (.branch (.leaf [199485164,206860012]) (.leaf [199565037,205181677,205139693,203743981,201787117])) (.branch (.leaf [202122990,199720686]) (.leaf []))))) (.branch (.branch (.branch (.branch (.leaf [204376816]) (.leaf [206734065])) (.branch (.leaf [199434994,204692210,203266802,206089970,204019442,199270130]) (.leaf [206964467,204851955]))) (.branch (.branch (.leaf [203835124,203178740]) (.leaf [202456821,201680629,202247925,202935029])) (.branch (.leaf [199302902,204094198,206513910,203343606,206877430]) (.leaf [202071799,198717175,203927287])))) (.branch (.branch (.branch (.leaf [203851512,204777208,200261368]) (.leaf [204569337])) (.branch (.leaf [204939002,199480058,204226298,204730106,205074170]) (.leaf [198828795,206786299,204205819,203007739]))) (.branch (.branch (.leaf [201469692]) (.leaf [206302973])) (.branch (.leaf [203145982,205594366]) (.leaf [204408575,202498815,199650047]))))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [201019136,205238016,203119360]) (.leaf [])) (.branch (.leaf [205534978]) (.leaf [206205699,205599491,200216323]))) (.branch (.branch (.leaf [204099332,206495492,203726596]) (.leaf [202125061,200315653,199951109,206451461])) (.branch (.leaf [204796678]) (.leaf [200115975,206377735,199335687,200239879,200348423])))) (.branch (.branch (.branch (.leaf [199425800]) (.leaf [])) (.branch (.leaf [199748362,198615818]) (.leaf []))) (.branch (.branch (.leaf [199686924,205744908,200104716]) (.leaf [199296781,204048141,201599757])) (.branch (.leaf [206654222,202646286]) (.leaf [201787151,199918351]))))) (.branch (.branch (.branch (.branch (.leaf []) (.leaf [202265361,204658449])) (.branch (.leaf [200245010]) (.leaf []))) (.branch (.branch (.leaf [203381524,199584532,206181140,205515540,202622740]) (.leaf [204121877,203147029,204712725])) (.branch (.leaf [201178902,200102678,201838358,199251734]) (.leaf [199488279])))) (.branch (.branch (.branch (.leaf [200062744,200476440]) (.leaf [205080345,202734361])) (.branch (.leaf [202016538,202598170,206365466]) (.leaf [199016219,204215067]))) (.branch (.branch (.leaf [202347292,205976348,205298460,202763036]) (.leaf [199472925,198861597])) (.branch (.leaf [201313054,199454494,199515934,201281310,206705438,202917662,201476894]) (.leaf [200297247,203532063,206310175,203971359,199408415,201419551])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [200151840,201687840,206252832]) (.leaf [])) (.branch (.leaf [204295970,206882594,199400226,204936994]) (.leaf [202693411,202538787]))) (.branch (.branch (.leaf [202476324,202565412]) (.leaf [203763493])) (.branch (.leaf [203378470,203737894,199919398]) (.leaf [204118823])))) (.branch (.branch (.branch (.leaf [202650408]) (.leaf [])) (.branch (.leaf [199861034,201560874,205696810,204273450,198914858]) (.leaf []))) (.branch (.branch (.leaf [205253420]) (.leaf [205973293,202137389])) (.branch (.leaf [204076846,200111918,205627182]) (.leaf [202343215,198993711,200793903,200054575]))))) (.branch (.branch (.branch (.branch (.leaf [205792048,201140016]) (.leaf [203463473,206268209,206951217,202344241,200123185])) (.branch (.leaf [200260402,204332850,198744882]) (.leaf []))) (.branch (.branch (.leaf [198631220,199455540]) (.leaf [202598197])) (.branch (.leaf [204360502]) (.leaf [203343671,205032247])))) (.branch (.branch (.branch (.leaf [202996536,201965368,205594424]) (.leaf [203154233,206798649,204189497])) (.branch (.leaf [200843066,205080378,204331834]) (.leaf [198949691,206626619,202458939,202566459]))) (.branch (.branch (.leaf [201606972,198786876]) (.leaf [198690621,201656125,202178365,200833853])) (.branch (.leaf [204821310,200709950]) (.leaf [205588287]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [200682304,203960128]) (.leaf [205207361,205043521,206950209,203819841,199419713,201676609])) (.branch (.leaf [201289538,202760002,202007362,206906178,200015682,206415682]) (.leaf [203110211,206840643]))) (.branch (.branch (.leaf [203833156,201117508,202590020]) (.leaf [])) (.branch (.leaf [202995526]) (.leaf [205439815,200203079,201122631])))) (.branch (.branch (.branch (.leaf [203901768,200600392,203608904,200105800,204712776]) (.leaf [198727497,199251785])) (.branch (.leaf [205465418]) (.leaf []))) (.branch (.branch (.leaf [199438156,201706316,204293964,200053580,205628236,201578316]) (.leaf [])) (.branch (.leaf []) (.leaf [203302735,205595471]))))) (.branch (.branch (.branch (.branch (.leaf [205997904]) (.leaf [206776145,204060497,204273489,202643281,201217873,201803601])) (.branch (.leaf [203583314,206452562,205989714,200642386,204457810]) (.leaf [198769491]))) (.branch (.branch (.leaf [200514388]) (.leaf [])) (.branch (.leaf [206013270,199466838,202538838]) (.leaf [205024087,203729751,204077911])))) (.branch (.branch (.branch (.leaf [202487640,201794392,206884696]) (.leaf [202996569,202264409])) (.branch (.leaf [203849562,204785498,206565210]) (.leaf [206375771,199310171,206521179,202650459]))) (.branch (.branch (.leaf []) (.leaf [201525085,202470237])) (.branch (.leaf [203207518,204325726,205279070,206358366,204746590,205090654]) (.leaf [204180319,205484895])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [199995232,199818080,204828512]) (.leaf [206434145,204771169])) (.branch (.leaf []) (.leaf [204192611,199666531]))) (.branch (.branch (.leaf [206422884]) (.leaf [204757861,204390245,198908773,206365541])) (.branch (.leaf [205551462]) (.leaf [206249831,199784295])))) (.branch (.branch (.branch (.leaf [202810216,201786216]) (.leaf [205908841,202887017,201133929,206481257])) (.branch (.leaf [198702954,205677418,203616106,200117098,206437226]) (.leaf [200364907,198738795,206283627,203558763]))) (.branch (.branch (.leaf [198697836,204189548]) (.leaf [203955053,205218669,200160109])) (.branch (.leaf [204463982,204579694,198632302]) (.leaf [203514735,202599279,199734127]))))) (.branch (.branch (.branch (.branch (.leaf [202247024]) (.leaf [201759601,203585393,200710001])) (.branch (.leaf [206886770]) (.leaf []))) (.branch (.branch (.leaf [201852788,202072948]) (.leaf [206156661,206686069,198780789,204729205,205073269])) (.branch (.leaf [204764022]) (.leaf [])))) (.branch (.branch (.branch (.leaf [204745592]) (.leaf [201522041,200960889,199284601,204015481,199266169])) (.branch (.leaf [205316986,204910458,199649146]) (.leaf [201135995,202449787,199449467]))) (.branch (.branch (.leaf [203807612]) (.leaf [204222333,205534077])) (.branch (.leaf [203067262,201483134,206911358,199874430,201922430]) (.leaf [])))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [200287104]) (.leaf [202220417,203775873,198878081])) (.branch (.leaf [206499714,200347522,204712834]) (.leaf [199251843]))) (.branch (.branch (.leaf [200669060,205358980,204104580,200487812]) (.leaf [205438853,206010245,198614917])) (.branch (.leaf [203528070,202571654]) (.leaf [202098567,200726407])))) (.branch (.branch (.branch (.leaf [205232008,206931848,206953352,202736520]) (.leaf [199791497])) (.branch (.leaf [205192074,201797514,200212362,199734154]) (.leaf [206010251,202683275,203723659]))) (.branch (.branch (.leaf [200907660,199908236,206272396]) (.leaf [203365261,202848141])) (.branch (.leaf [201008014,204146574,198705038,200515470,198931342,200235918]) (.leaf [198647695]))))) (.branch (.branch (.branch (.branch (.leaf [202891152,205096848,202538896]) (.leaf [203030417,202606481])) (.branch (.leaf [202258322,202549138]) (.leaf [202328979,201416595,202263443,199921555,199697299]))) (.branch (.branch (.leaf [201486228,204055444,202151828,200726420]) (.leaf [199059349,204011413,202934165,202650517])) (.branch (.leaf [201783190]) (.leaf [199221143,200733591,199489431,204740503,205084567])))) (.branch (.branch (.branch (.leaf [198860696]) (.leaf [203195289,204713881])) (.branch (.leaf [202924954,199252890]) (.leaf []))) (.branch (.branch (.leaf [202225564,204222364,199660444,206481308]) (.leaf [199520157,206826397,206437277])) (.branch (.leaf [204387230]) (.leaf [204876703,205545375,200472479,201911199])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [198855584,201302944,201692064,202994592,202984352]) (.leaf [202675105,200742817,206361505])) (.branch (.leaf [202002338,201658274,203967394,199734178]) (.leaf [199734179,199068579,200279971,200907683,206390179,206471075,201683875]))) (.branch (.branch (.leaf [200358820]) (.leaf [200873893,198913957])) (.branch (.leaf [201588646,204189606,199405478]) (.leaf [203414439,201993127,200571815,198626215,202539943])))) (.branch (.branch (.branch (.leaf [199193512,198745000]) (.leaf [204031913,205490089,205963177,203664297])) (.branch (.leaf [203462570]) (.leaf [203242411,199529387,206238635,203094955,200710059]))) (.branch (.branch (.leaf [204263340,201281452,199536556,203759532,202651564]) (.leaf [200321965])) (.branch (.leaf [202693550]) (.leaf []))))) (.branch (.branch (.branch (.branch (.leaf [202011568,202224560,200522672]) (.leaf [203940785,200465329])) (.branch (.leaf [202428338,199868338,204160946,199235506]) (.leaf [202877875,206937011,202539955]))) (.branch (.branch (.leaf []) (.leaf [205810613,203964341,205026229,203136949,199704501])) (.branch (.leaf [202333110,199362486,205204406,202028982,204474294,199647158]) (.leaf [201581495])))) (.branch (.branch (.branch (.leaf [206414776]) (.leaf [198662073,203407289])) (.branch (.leaf [202889146,206798778,198871994]) (.leaf [199452603]))) (.branch (.branch (.leaf [204742588]) (.leaf [205511613,200052669,205724605,204190653])) (.branch (.leaf [203723710]) (.leaf [205371327,199219135,201203647]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [203992000,200186816,203196352]) (.leaf [203924417,200991681,198808513,201430977])) (.branch (.leaf [203338690,202991554,206264258,200711106,202456002]) (.leaf [202934211]))) (.branch (.leaf []) (.branch (.leaf [205786054,204200902]) (.leaf [202252231,200216519,198925255])))) (.branch (.branch (.branch (.leaf [206693320,201948104,205463496,203406280,199839688]) (.leaf [199085001,198846409,198940617,205450185])) (.branch (.leaf [203799498,201011146,200179658]) (.leaf [198850507]))) (.branch (.branch (.leaf [199470028,206329804,206514124]) (.leaf [202588109,198753229,206470093,204456909])) (.branch (.leaf [206678990,201119694]) (.leaf [205264847,206281679,206625743,200192975,202713039,206634959,200102863]))))) (.branch (.branch (.branch (.branch (.leaf [205739984,199194576,202654672,198724560]) (.leaf [199968721,200066001])) (.branch (.leaf [204372946,199766994]) (.leaf [204237779]))) (.branch (.branch (.leaf [201201620,201053140,205195220,205539284,199931860]) (.leaf [200329173])) (.branch (.leaf [206481366]) (.leaf [206437335])))) (.branch (.branch (.branch (.leaf []) (.leaf [203723737,200234969,200115161,199405529])) (.branch (.leaf [205875162,198766554]) (.leaf []))) (.branch (.branch (.leaf [201899996,204016604,203480028,206000092,199734236]) (.leaf [202481629,204031965,199282653])) (.branch (.leaf [206012382,204858334]) (.leaf [200822751,200167391,202826719,206880735])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [200542176,201867232]) (.leaf [200813537])) (.branch (.leaf [205089762,203203554,201419746]) (.leaf [201145315,202503139,206253027,203146211]))) (.branch (.branch (.leaf [199164900,201105380,204714980,199080932]) (.leaf [204638181])) (.branch (.leaf [206451686,203522022,202615782]) (.leaf [204609511,206821351,202982375])))) (.branch (.branch (.branch (.leaf [202328040]) (.leaf [205779945])) (.leaf [])) (.branch (.branch (.leaf []) (.leaf [204810221,205154285,206482413])) (.branch (.leaf [198992878,201117678,199037934,203756526,200228846,206279662,206438382,199452654]) (.leaf [201783279,200570863,204468207,201783279]))))) (.branch (.branch (.branch (.branch (.leaf [200981488,203921392]) (.leaf [])) (.branch (.leaf [200214514,200413170,198637554,199730162,200252402,200054770]) (.leaf [201852915,201520115,201733107,200541171,201138163,205081587,205855731,199975923,199735283]))) (.branch (.branch (.leaf [203449332,199620596,199752692,204014580,199265268,199918580]) (.leaf [205615093,202456053])) (.branch (.leaf [201578486,202518518,199802870]) (.leaf [201986039,199657463,199326711,202244087])))) (.branch (.branch (.branch (.leaf [201458680,203472888,203792376,203723768]) (.leaf [203265017,204933113,201537529])) (.branch (.leaf [206393338,206087162,203228154,206370810,200428538,205644794,201799674]) (.leaf [204060667,201932795]))) (.branch (.branch (.leaf [203420668,205070332,203692028,204726268,205070332]) (.leaf [206527485,198695933])) (.branch (.leaf [198738942]) (.leaf [201123839,202446847,204195839,200466431,199041023])))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def l : lowValues 198602359 206990967=L := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def t : makeTrie 10 L=T := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hit0 : List ℕ := eval% hitsAt T 198602359 206990967 0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def eq0 : hitsAt T 198602359 206990967 0=hit0 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hit1 : List ℕ := eval% hitsAt T 198602359 206990967 1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def eq1 : hitsAt T 198602359 206990967 1=hit1 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hit2 : List ℕ := eval% hitsAt T 198602359 206990967 2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def eq2 : hitsAt T 198602359 206990967 2=hit2 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hit3 : List ℕ := eval% hitsAt T 198602359 206990967 3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def eq3 : hitsAt T 198602359 206990967 3=hit3 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hit4 : List ℕ := eval% hitsAt T 198602359 206990967 4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def eq4 : hitsAt T 198602359 206990967 4=hit4 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hit5 : List ℕ := eval% hitsAt T 198602359 206990967 5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def eq5 : hitsAt T 198602359 206990967 5=hit5 := by decide +kernel

private def H : List ℕ := [hit0,hit1,hit2,hit3,hit4,hit5].flatten
private theorem hit_eq : hits T 198602359 206990967=H := by
  unfold hits H
  rw [List.flatMap_def,show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.map_cons,List.map_nil,eq0,eq1,eq2,eq3,eq4,eq5]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def lowTally : tally 12 L=2703 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hitTally : tally 12 H=60 := by decide +kernel

set_option maxRecDepth 8000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  have numeric := page_result 198602359 206990967 2703 60 2643 L H T (by decide)
    l t hit_eq lowTally hitTally (by decide)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3
  refine (congrArg Finset.card ?_).trans numeric
  apply Finset.ext
  intro q
  simp only [mem_filter] <;> rfl

end Sparse148Arithmetic

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := Sparse148Arithmetic.answer
