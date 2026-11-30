import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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

def hitRow (tree : PointTrie) (a b k u : ℕ) : List ℕ :=

    if u < b-156659319 then
      ((clipped ((List.range 51).map (fun i => v 50 - v i)) k (a-(156659319+u)) (b-(156659319+u))).map
        (fun d => 156659319+d+u)).filter (fun q => containsTrie q 10 tree)
    else []
def hitsAt (tree : PointTrie) (a b k : ℕ) : List ℕ :=
  let ups := (List.range' 51 17).map (fun i => v i - v 50)
  (sums ups k).flatMap (hitRow tree a b k)

private theorem filter_inactive (a b k : ℕ) (tree : PointTrie) (ups : List ℕ) :
    ups.flatMap (hitRow tree a b k) =
      (ups.filter (fun u => decide (u<b-156659319))).flatMap (hitRow tree a b k) := by
  induction ups with
  | nil => rfl
  | cons x xs ih =>
    by_cases ok : x<b-156659319
    · simp [ok,ih]
    · have empty : hitRow tree a b k x=[] := by simp only [hitRow,if_neg ok]
      simp [ok,empty,ih]

def hits (tree : PointTrie) (a b : ℕ) : List ℕ :=
  (List.range 6).flatMap (hitsAt tree a b)

private theorem hit_spec (tree : PointTrie) (a b q : ℕ) :
    q∈hits tree a b ↔ q∈highValues a b ∧ containsTrie q 10 tree=true := by
  simp only [hits, highValues, List.mem_flatMap]
  constructor
  · rintro ⟨k,hk,h⟩
    simp only [hitsAt,List.mem_flatMap] at h
    obtain ⟨u,hu,good⟩ := h
    unfold hitRow at good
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
    · unfold hitRow
      rw [if_pos ‹u < b-156659319›]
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
private def L : List ℕ := eval% lowValues 198602359 202762739
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def T : PointTrie := (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [201114624]) (.leaf [200924161,201466881,201918465,201119745,199646209])) (.branch (.leaf [200102914]) (.leaf [202376195,202631171,200488963,198724611]))) (.branch (.branch (.leaf [199379972]) (.leaf [200211461])) (.branch (.leaf [201365510,200898566]) (.leaf [])))) (.branch (.branch (.branch (.leaf [201813000,202107912,202622984]) (.leaf [200172553,199438345,200235017,202565641,200344585])) (.branch (.leaf []) (.leaf [202099723,200080395,199603211]))) (.branch (.branch (.leaf [198611980]) (.leaf [200464397,198766605])) (.leaf [])))) (.branch (.branch (.branch (.branch (.leaf [198941712]) (.leaf [201782289])) (.branch (.leaf []) (.leaf [199046163,199405587]))) (.branch (.leaf []) (.branch (.leaf [199276566]) (.leaf [199655447,200506391])))) (.branch (.branch (.branch (.leaf []) (.leaf [198745113,201144345])) (.branch (.leaf [199776282,200471578]) (.leaf []))) (.branch (.branch (.leaf [201078812]) (.leaf [198994973])) (.branch (.leaf [200326174,199485470]) (.leaf [200726559,198857759])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [199650336]) (.leaf [])) (.branch (.leaf [200292386,199896098,201783330]) (.leaf []))) (.branch (.branch (.leaf []) (.leaf [200919077,198748197,202488869])) (.branch (.leaf [200911910]) (.leaf [202725415,202653735,198809639,200222759])))) (.branch (.branch (.branch (.leaf [199452712]) (.leaf [])) (.branch (.leaf [202053674,202711082,201679914,199406634,202244138]) (.leaf [201866283,200246315]))) (.branch (.branch (.leaf [199306284,199745580,198911020]) (.leaf [201605165])) (.branch (.leaf []) (.leaf [202456111]))))) (.branch (.branch (.branch (.branch (.leaf [201752624]) (.leaf [201152561,198659121])) (.branch (.leaf [200024114,200135730]) (.leaf [200267827,200490035,201317427,198757427,201793587]))) (.branch (.branch (.leaf [200300596,202560564,199646260]) (.leaf [199723061,198922293])) (.branch (.leaf []) (.leaf [199160887])))) (.branch (.branch (.leaf []) (.branch (.leaf [201108538]) (.leaf [198978619,201119803]))) (.branch (.branch (.leaf [202352700,200482876,200102972,200344636]) (.leaf [198799421,198724669])) (.branch (.leaf [201386046,199513150]) (.leaf [198964287,199453759,198612031]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [198946880,200157248]) (.leaf [201798721,199925825])) (.branch (.leaf []) (.leaf [199056451]))) (.branch (.branch (.leaf [201470020,201866308,201427012]) (.leaf [199302213])) (.branch (.leaf [199772230,202084422,202457158]) (.leaf [202671175,198766663])))) (.branch (.branch (.branch (.leaf [202265672]) (.leaf [200874057,200351817,200627273])) (.branch (.leaf []) (.leaf [199340107]))) (.branch (.branch (.leaf []) (.leaf [200462413,200102989,199734349])) (.branch (.leaf [199137358,200817742,199809102]) (.leaf [199694415]))))) (.branch (.branch (.branch (.leaf []) (.branch (.leaf [199803986,202589266,201816146,201120850,198647890,198857810]) (.leaf [201492563,199731283,200476755,200104019]))) (.branch (.branch (.leaf [201981012,200062036,198725716]) (.leaf [199339093,200988757,202549333])) (.branch (.leaf []) (.leaf [200478807,202700887])))) (.branch (.branch (.branch (.leaf [199658584]) (.leaf [199024729])) (.branch (.leaf [202276954]) (.leaf [199236699]))) (.branch (.branch (.leaf [200597596,202441820,201783388]) (.leaf [])) (.branch (.leaf [199834718,200047710,198767710]) (.leaf [201763935,198911071])))))) (.branch (.branch (.branch (.branch (.leaf []) (.branch (.leaf []) (.leaf [199863395,201787491,198748259,198961251]))) (.branch (.branch (.leaf [201113700,200677476,199852132,199679076,202244196]) (.leaf [])) (.branch (.leaf [199827558,200971366,199843942]) (.leaf [199309415])))) (.branch (.branch (.branch (.leaf [200701032,199252072]) (.leaf [199552105,198765673])) (.branch (.leaf [199000170]) (.leaf [198808683]))) (.branch (.branch (.leaf [201379948,202667116,199346284,200377452]) (.leaf [200760429])) (.branch (.leaf [200542318,199646318]) (.leaf [198644847]))))) (.branch (.branch (.branch (.branch (.leaf [202248304]) (.leaf [202551409,198809713])) (.branch (.leaf []) (.leaf [201784435]))) (.branch (.branch (.leaf [202024052,202596468,200465524]) (.leaf [201548917,202539125])) (.branch (.leaf [200344694]) (.leaf [202287223])))) (.branch (.branch (.branch (.leaf []) (.leaf [200937593,202708089,199647353,198612089])) (.branch (.leaf [200730746,202650746]) (.leaf [200883323,202245243,199262331]))) (.branch (.branch (.leaf []) (.leaf [200292477])) (.branch (.leaf []) (.leaf [202193023,201937023])))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [198988928]) (.leaf [198997121,199797889,200316033])) (.branch (.leaf [198890626]) (.leaf [200950915]))) (.branch (.branch (.leaf [201103492,199774340,199055492]) (.leaf [199647365])) (.leaf []))) (.branch (.branch (.branch (.leaf [201992328,199687304,201914504]) (.leaf [201863305])) (.branch (.leaf [200224906,202518666]) (.leaf [199839883,200583307]))) (.branch (.branch (.leaf [200080524,198857868,200208524]) (.leaf [198666381,200345741])) (.branch (.leaf [201696398]) (.leaf [201700495,200767631,198943887]))))) (.branch (.branch (.branch (.branch (.leaf [199765136,198613136,200710288,200232080]) (.leaf [199108753])) (.branch (.leaf [200552594]) (.leaf [198695059]))) (.branch (.branch (.leaf [199555220,201984148,198604948]) (.leaf [199312533])) (.branch (.leaf [198888598,199930006]) (.leaf [199995543])))) (.branch (.branch (.branch (.leaf [200497304,201779352]) (.leaf [199298201,199821465,198911129])) (.leaf [])) (.branch (.leaf []) (.branch (.leaf [198804638,199784606]) (.leaf [200941727])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [199803040]) (.leaf [202727585,200468641])) (.branch (.leaf [201486498]) (.leaf [198858915]))) (.branch (.branch (.leaf []) (.leaf [201679013])) (.branch (.leaf [199357606]) (.leaf [])))) (.branch (.branch (.branch (.leaf [199041192,202634408]) (.leaf [200671401,198621353,201256105])) (.branch (.leaf [201063594]) (.leaf [202577067]))) (.branch (.branch (.leaf [201488556]) (.leaf [200471725])) (.branch (.leaf [199093422,199262382]) (.leaf [199741615]))))) (.branch (.branch (.branch (.branch (.leaf [199085232,199502000,200961200,198912176]) (.leaf [])) (.branch (.leaf [200719538]) (.leaf [201298099,202644659]))) (.branch (.branch (.leaf [199188660,198655156]) (.leaf [201984181])) (.branch (.leaf [199477430]) (.leaf [202556599,199918775])))) (.branch (.branch (.branch (.leaf [201002168,199135416,202756280]) (.leaf [])) (.branch (.leaf [201417914]) (.leaf []))) (.branch (.branch (.leaf []) (.leaf [198658237,199685309])) (.branch (.leaf [198857918,200175806]) (.leaf [200724671,200208575]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [199791808]) (.leaf [199734465])) (.branch (.leaf []) (.leaf [200232131]))) (.branch (.branch (.leaf []) (.leaf [201671877])) (.branch (.leaf []) (.leaf [201690311])))) (.branch (.branch (.leaf []) (.branch (.leaf []) (.leaf [199388363,201423051,201779403]))) (.branch (.branch (.leaf [202565836]) (.leaf [201971917,202152141])) (.branch (.leaf [199666894,200036558,200815822]) (.leaf []))))) (.branch (.branch (.branch (.branch (.leaf [199931088]) (.leaf [200335569])) (.branch (.leaf []) (.leaf [198653139]))) (.branch (.branch (.leaf [198688980,200468692]) (.leaf [202612949,199455957])) (.branch (.leaf [200472790]) (.leaf [])))) (.branch (.branch (.branch (.leaf [202675416]) (.leaf [])) (.branch (.leaf [202177754,200280282]) (.leaf [199654619,200058075]))) (.branch (.leaf []) (.branch (.leaf [199295198]) (.leaf [200015071])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [199460064]) (.leaf [])) (.branch (.leaf [199475426]) (.leaf [199714019,202683619]))) (.branch (.branch (.leaf [200322276]) (.leaf [201143525])) (.branch (.leaf []) (.leaf [200713447])))) (.branch (.branch (.branch (.leaf [199262440]) (.leaf [199478505])) (.branch (.leaf [198980842,202717418,199503082]) (.leaf [201022699]))) (.branch (.branch (.leaf [201930988]) (.leaf [200739053,201298157])) (.branch (.leaf []) (.leaf [201957615,200241391]))))) (.branch (.branch (.branch (.branch (.leaf [198690032]) (.leaf [200406257,202506481])) (.branch (.leaf []) (.leaf [200264947]))) (.branch (.branch (.leaf []) (.leaf [200429813])) (.branch (.leaf [201381110]) (.leaf [200364279,199463159])))) (.branch (.branch (.branch (.leaf [201389304,198985976,199405816]) (.leaf [199961849,200208633])) (.branch (.leaf [198911226,198605050]) (.leaf [201812219]))) (.branch (.branch (.leaf [200998140,200679676]) (.leaf [199226621,201977085,201170173,200232189])) (.branch (.leaf [200153342]) (.leaf [199839999,198775039,199263487]))))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [199414016]) (.leaf [200241409])) (.branch (.leaf [199027970]) (.leaf [198811907,201913603]))) (.branch (.branch (.leaf [198862084,202145028,200501508]) (.leaf [201442565,200017157,201779461])) (.branch (.leaf [198613254,200666374]) (.leaf [])))) (.branch (.branch (.branch (.leaf [200269064,198884616]) (.leaf [199658761,198817033])) (.branch (.leaf [199279882,199263498]) (.leaf [201201931]))) (.branch (.branch (.leaf [202608908,199560460,199510284]) (.leaf [202701069,199452941])) (.branch (.leaf [200468750]) (.leaf [198935823,199574799,202346767]))))) (.branch (.branch (.branch (.branch (.leaf [200081680,201329936,200209680]) (.leaf [199951633])) (.branch (.leaf [200467730]) (.leaf [199092499,201900307,202513683]))) (.branch (.branch (.leaf [200070420,200233236,202456340]) (.leaf [202761493])) (.branch (.leaf [200167702]) (.leaf [202044695,202550551])))) (.branch (.branch (.branch (.leaf []) (.leaf [199926041])) (.branch (.leaf []) (.leaf [201371931,199993627]))) (.branch (.branch (.leaf [202222876,202662172,201780508]) (.leaf [201760029])) (.branch (.leaf [201593118,201833758]) (.leaf [202505503,201177375])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [200160544,201120032]) (.leaf [198782241,200103201])) (.branch (.leaf [198724898]) (.leaf []))) (.branch (.branch (.leaf [200935716,202393892]) (.leaf [201924901,200469797])) (.branch (.leaf [200017190,199998758,202294566]) (.leaf [])))) (.branch (.branch (.branch (.leaf [200872232]) (.leaf [200413481,199907625])) (.branch (.leaf []) (.leaf [198824235,199252267]))) (.branch (.branch (.leaf [200335660,198766892,201676076]) (.leaf [198709549])) (.branch (.leaf [201870638,202573102]) (.leaf [201439535]))))) (.branch (.branch (.branch (.branch (.leaf [198694192,199093552,200040752,199696688]) (.leaf [200606001])) (.branch (.leaf [200282418,200721714]) (.leaf []))) (.branch (.branch (.leaf [199186740,198873396]) (.leaf [])) (.branch (.leaf [202331446,199511350,199737654]) (.leaf [])))) (.branch (.branch (.branch (.leaf [200395064,202539320]) (.leaf [200255801,201665849])) (.branch (.leaf [200649018]) (.leaf [198662459,198651195]))) (.branch (.branch (.leaf []) (.leaf [202650941])) (.branch (.leaf [202552638]) (.leaf [200074559]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [201840960]) (.leaf [201549121,199808321,201305409,201783617])) (.branch (.leaf [200873282,199370050]) (.leaf [201707843]))) (.branch (.branch (.leaf [199420228,200691012]) (.leaf [200063301,199312709])) (.branch (.leaf [201422150]) (.leaf [199119175])))) (.branch (.branch (.branch (.leaf [202301768]) (.leaf [200269129,202244425])) (.branch (.leaf [201525578,201571658]) (.leaf [199558475]))) (.branch (.branch (.leaf []) (.leaf [199839053])) (.branch (.leaf [202751310,198908238]) (.leaf [202657103]))))) (.branch (.branch (.branch (.branch (.leaf [199242064]) (.leaf [202722641])) (.branch (.leaf [202561874,199703890]) (.leaf [200710483,199646547]))) (.branch (.branch (.leaf [201793876,199172436]) (.leaf [])) (.branch (.leaf [201965910,199396694,200057174]) (.leaf [200920407])))) (.branch (.branch (.branch (.leaf []) (.leaf [202100057,199631193,199896409])) (.branch (.leaf [201535834,202329434,200402266]) (.leaf [198961499,200344923]))) (.branch (.branch (.leaf []) (.leaf [201993565,198669661,200468829])) (.branch (.leaf [201225566,198612318]) (.leaf [201618783,200208735,201676127])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [200084832,198830432]) (.leaf [])) (.branch (.leaf [202379618,199886178,199650658]) (.leaf [199745891]))) (.branch (.branch (.leaf [200810852,201023844,202371428]) (.leaf [202740069])) (.leaf []))) (.branch (.branch (.branch (.leaf [201433448]) (.leaf [198648169,198861161])) (.branch (.leaf [202040682,202587498,200577386,200828266,198872426]) (.leaf [201570667]))) (.branch (.branch (.leaf [200192364]) (.leaf [202640749,200138093,198712685])) (.branch (.leaf [200600942]) (.leaf [198665583]))))) (.branch (.branch (.branch (.branch (.leaf [198915440]) (.leaf [198858097])) (.branch (.leaf [200009074]) (.leaf [202269043]))) (.branch (.branch (.leaf [200890740]) (.leaf [200131957,201553269])) (.branch (.leaf [200234358,200536438,202148214]) (.leaf [199252343,199158135])))) (.branch (.branch (.branch (.leaf [200068472]) (.leaf [])) (.branch (.leaf [199323002]) (.leaf [201994619]))) (.branch (.branch (.leaf []) (.leaf [200592765,198968701])) (.branch (.leaf [199279998,200932734,198911358]) (.leaf [200837503,201889151])))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf []) (.leaf [200341889,199200129])) (.leaf [])) (.branch (.branch (.leaf [199734660]) (.leaf [199449989,200818053])) (.branch (.leaf []) (.leaf [198660487,202349959])))) (.branch (.branch (.branch (.leaf [201799048]) (.leaf [201763209,200782217])) (.branch (.leaf [199403914,201910666]) (.leaf []))) (.branch (.branch (.leaf []) (.leaf [199910797,199259533])) (.branch (.leaf [200227214,201721230]) (.leaf [199121295,201708943]))))) (.branch (.branch (.branch (.branch (.leaf [200954256,199567760]) (.leaf [200466833,201873809,199752081])) (.branch (.leaf [202392978]) (.leaf [199447955]))) (.branch (.branch (.leaf [201603476,199080340,199445908]) (.leaf [198968725,201852309,200426901])) (.branch (.leaf [202216854]) (.leaf [199457175])))) (.branch (.branch (.branch (.leaf []) (.leaf [200450457,201676185])) (.branch (.leaf [201787802,198977946,199754138,199417242,202546586]) (.leaf [199852443]))) (.branch (.branch (.leaf [198717852]) (.leaf [])) (.branch (.leaf [202677662]) (.leaf [200694175,200343967,198667679,202658207])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [200457632,201214368,199922080]) (.leaf [199499169])) (.branch (.leaf [200000930,202569122]) (.leaf [202612131,199523747]))) (.branch (.branch (.leaf [199018916,200881572,202105252,199780772]) (.leaf [200966565,201812389,201888165,199614885])) (.branch (.leaf [199013798]) (.leaf [])))) (.branch (.branch (.branch (.leaf [200079784]) (.leaf [198741417,202462633])) (.branch (.leaf [199312810]) (.leaf []))) (.branch (.branch (.leaf [201342380,202618284]) (.leaf [])) (.branch (.leaf []) (.leaf [198963631,199464367]))))) (.branch (.branch (.branch (.branch (.leaf [201609648,200778160,201677232]) (.leaf [201045425,200309169,199736753])) (.branch (.leaf []) (.leaf [199693747,198753715]))) (.branch (.branch (.leaf [201630132,200469940]) (.leaf [201477557,200523189,200717749,202569141])) (.branch (.leaf [202028470,202467766,198650294]) (.leaf [])))) (.branch (.branch (.branch (.leaf [200120760,200493496,201281976]) (.leaf [201696697,198981049,200265145,202551737])) (.branch (.leaf [200164794,198886842]) (.leaf [199074235,200325563,200259003,199406011]))) (.branch (.branch (.leaf [200489404,199016892]) (.leaf [198831549,201910717])) (.branch (.leaf [201503166]) (.leaf [200282559]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [199318976,202040768]) (.leaf [200485313])) (.branch (.leaf [200528322,200692162,201131458]) (.leaf [201023939,200114627]))) (.branch (.branch (.leaf [198928836,198736324]) (.leaf [200077765])) (.branch (.leaf [199291334,199667142]) (.leaf [200695239,202366407,201829831])))) (.branch (.branch (.branch (.leaf [200378824,198953416]) (.leaf [200730057])) (.leaf [])) (.branch (.branch (.leaf [199506380,199719372,199320012]) (.leaf [201435597,199262669,201419213])) (.branch (.leaf [200026574,201858510,200138190,198778318]) (.leaf []))))) (.branch (.branch (.branch (.branch (.leaf [201077200,199651792,200519120,199453136]) (.leaf [201459153,200536529])) (.branch (.leaf [199523794]) (.leaf [200503763,199344595,199748051]))) (.branch (.leaf []) (.branch (.leaf []) (.leaf [199478743,202456535])))) (.branch (.branch (.branch (.leaf [198661592,200467928]) (.leaf [201945561])) (.branch (.leaf [202621402,198717914]) (.leaf [199613915,202563035]))) (.branch (.branch (.leaf []) (.leaf [202606045,200266205,199649757,200054237])) (.branch (.leaf [200208862]) (.leaf [199939551])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [200556000]) (.leaf [200410593,199796193,202406369,200289761])) (.branch (.leaf [201695714,200232418]) (.leaf [200074723,201795043,201120227]))) (.branch (.branch (.leaf [202203620,200103396]) (.leaf [201186789,198725093])) (.branch (.leaf [201506278,199590374,199808486,199741926]) (.leaf [199570919])))) (.branch (.branch (.branch (.leaf [199484904,202556904]) (.leaf [201837033])) (.branch (.leaf [201779690]) (.leaf [199576043,199808491,202255851]))) (.branch (.branch (.leaf []) (.leaf [201943533])) (.branch (.leaf [202574318]) (.leaf [198738415,202108399,198767087]))))) (.branch (.branch (.branch (.branch (.leaf [200543728,199850480]) (.leaf [])) (.branch (.leaf [200526322]) (.leaf [200930803,202027507,201728499,200506867,200468979]))) (.branch (.branch (.leaf [201220596,201433588]) (.leaf [199218677,199657973])) (.branch (.leaf [198825462,199038454,198774262]) (.leaf [200754679,201910775])))) (.branch (.branch (.leaf []) (.branch (.leaf [202156538,201238010,200479226]) (.leaf [200778235,200221179]))) (.branch (.branch (.leaf [198822396,198842876]) (.leaf [199917053,200356349])) (.branch (.leaf []) (.leaf [199661055])))))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [198867456,199080448,198623744,201419264]) (.leaf [200796673])) (.branch (.leaf [200563202]) (.leaf [202325507]))) (.branch (.branch (.leaf [199938564,201783812]) (.leaf [200820229])) (.branch (.leaf [198603270,198884870]) (.leaf [])))) (.branch (.branch (.branch (.leaf [201418248]) (.leaf [201253385,199788041,199020041])) (.branch (.leaf [202044938]) (.leaf [199368203]))) (.branch (.branch (.leaf [201014796,202244620]) (.leaf [202367501])) (.branch (.leaf [201911822]) (.leaf []))))) (.branch (.branch (.branch (.branch (.leaf [200202768,200054288]) (.leaf [201207313])) (.branch (.leaf []) (.leaf [199561747,198869523]))) (.branch (.branch (.leaf [199255572]) (.leaf [])) (.branch (.leaf [201056790,199073302,199646742]) (.leaf [200730135])))) (.branch (.branch (.branch (.leaf []) (.leaf [202585625])) (.branch (.leaf []) (.leaf [201901595,199921179]))) (.branch (.branch (.leaf [200314396]) (.leaf [199413277])) (.branch (.leaf [200345118]) (.leaf [202245663,200304159,201428511])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [200337952,198922784]) (.leaf [202542625,198612513])) (.branch (.leaf [198860322,199695906]) (.leaf [202362403]))) (.branch (.branch (.leaf []) (.leaf [202256933])) (.branch (.leaf [202654246]) (.leaf [200291879,199747111,199960103])))) (.branch (.branch (.branch (.leaf [202228264,201526824,201676328,201885224]) (.leaf [198704681,199817769])) (.branch (.leaf [200759850]) (.leaf []))) (.branch (.branch (.leaf [201699884]) (.leaf [198902317,199764525])) (.branch (.leaf [198731310]) (.leaf [200442415,200445487,200658479]))))) (.branch (.branch (.branch (.branch (.leaf [199123504,202374704,201452080,202568240]) (.leaf [200574513,202632753])) (.branch (.leaf [202020402,198712882,198925874,201616946,199460402]) (.leaf [200642099]))) (.branch (.branch (.leaf [200190516,202398260,198858292]) (.leaf [202280501,199941685,200462901])) (.branch (.leaf [202135094,199423542]) (.leaf [201202231,200933943,200665655])))) (.branch (.branch (.branch (.leaf [198730296,199733816]) (.leaf [200047161,202463801])) (.branch (.leaf [201419322]) (.leaf []))) (.branch (.branch (.leaf [200115772,200713788]) (.leaf [201936445,199932477,198647357])) (.branch (.leaf [201910846]) (.leaf [201741887,202212927]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [199982656,200087104,202548800]) (.leaf [200507969,198911553])) (.branch (.leaf [199994946,200251970]) (.leaf []))) (.branch (.branch (.leaf [200869444]) (.leaf [200071749,202634821,198958661,199171653,201127493])) (.branch (.leaf [200887878,200110662]) (.leaf [200010311,198732359])))) (.branch (.branch (.branch (.leaf [200794696,200902216]) (.leaf [199514697])) (.branch (.leaf [200574538,200911434,200054346]) (.leaf [198976075]))) (.branch (.branch (.leaf [200761932]) (.leaf [])) (.branch (.leaf [202181198]) (.leaf []))))) (.branch (.branch (.branch (.branch (.leaf [201255504,200548944]) (.leaf [198774353,201420369])) (.branch (.leaf [199679570,202458706,202579538]) (.leaf [198690387,201616979]))) (.branch (.branch (.leaf [199060052,199605844,201937492]) (.leaf [199730773])) (.branch (.leaf [201227862,199566934]) (.leaf [198764119,199421527,200964695,199539287])))) (.branch (.branch (.branch (.leaf [201172568,199029336]) (.leaf [201542233])) (.branch (.leaf []) (.leaf [201147995,201726555]))) (.branch (.leaf []) (.branch (.leaf []) (.leaf [200464991])))))) (.branch (.branch (.branch (.branch (.branch (.leaf []) (.leaf [200055393])) (.branch (.leaf []) (.leaf [198981219]))) (.branch (.branch (.leaf [199646820]) (.leaf [199424613])) (.branch (.leaf [201791078]) (.leaf [198717031])))) (.branch (.branch (.branch (.leaf [202279528]) (.leaf [])) (.branch (.leaf []) (.leaf [201301611,199441003,199733867]))) (.branch (.branch (.leaf [199849580]) (.leaf [200097389,201611885,199737965])) (.branch (.leaf [202251886]) (.leaf [199415407,198834799,199274095]))))) (.branch (.branch (.branch (.branch (.leaf [198647408]) (.leaf [198648433])) (.branch (.leaf []) (.leaf [202548851]))) (.branch (.branch (.leaf []) (.leaf [202072693,201473653,198654581])) (.branch (.leaf [200370806]) (.leaf [])))) (.branch (.branch (.branch (.leaf [199272056,199654008]) (.leaf [201563769])) (.branch (.leaf [200580730,201502330,200387194,200394362]) (.leaf [199601787]))) (.branch (.branch (.leaf []) (.leaf [199101053,201733757])) (.branch (.leaf [202492542,201676414]) (.leaf [])))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [200220288,200352384]) (.leaf [])) (.branch (.leaf [198908546,201250434,201941634]) (.leaf [198619779]))) (.branch (.branch (.leaf [199804548,200243844]) (.leaf [199799429,202559109])) (.branch (.leaf []) (.leaf [200179335])))) (.branch (.branch (.branch (.leaf [201705096]) (.leaf [199171721])) (.branch (.leaf [200349322,202670730]) (.leaf [200630923]))) (.branch (.branch (.leaf [202226316,201791116]) (.leaf [201534093,201126541])) (.branch (.leaf []) (.leaf [198983311,199254671]))))) (.branch (.branch (.branch (.branch (.leaf [199262864]) (.leaf [])) (.branch (.leaf [200465042]) (.leaf [200002195]))) (.branch (.branch (.leaf []) (.leaf [199188117,200480405])) (.branch (.leaf [199013014,198865558]) (.leaf [202222231,199646871])))) (.branch (.branch (.branch (.leaf []) (.leaf [200197785])) (.branch (.leaf []) (.leaf [199766683]))) (.branch (.branch (.leaf [202541724]) (.leaf [200536733,199931549])) (.branch (.leaf []) (.leaf [199025311])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [198680224,200730272]) (.leaf [199363233,199576225,202264225,202653345,200209057])) (.branch (.leaf [201292450,198845090,199918242]) (.leaf [202581667,198918819]))) (.branch (.branch (.leaf [199409316]) (.leaf [200535717,202746533,200232613,199733925])) (.branch (.leaf [201316006]) (.leaf [199380647])))) (.branch (.branch (.branch (.leaf [202649256]) (.leaf [])) (.branch (.leaf [198647466]) (.leaf [201788075]))) (.branch (.branch (.leaf []) (.leaf [201779885,202548909])) (.leaf [])))) (.branch (.branch (.branch (.branch (.leaf []) (.leaf [199265969])) (.branch (.leaf [202172082]) (.leaf []))) (.branch (.branch (.leaf []) (.leaf [200752821])) (.branch (.leaf [202585782,200332982,200545974,200469174]) (.leaf [202262199,199076535,201552567,198610615,200712887,202565303])))) (.branch (.branch (.branch (.leaf [200326840]) (.leaf [201961145,199456441])) (.branch (.leaf []) (.leaf [200423099]))) (.branch (.branch (.leaf [202757820,200350396,201781948,199734972]) (.leaf [])) (.branch (.leaf [202553022]) (.leaf []))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [202459840]) (.leaf [198648513])) (.branch (.leaf [200497858]) (.leaf [202664643]))) (.branch (.branch (.leaf [200662724,201897668,202549956]) (.leaf [])) (.branch (.leaf []) (.leaf [199679687])))) (.branch (.branch (.branch (.leaf []) (.leaf [199844553])) (.branch (.leaf [199687882]) (.leaf []))) (.branch (.branch (.leaf [202522316,198724300,201123532,200465100]) (.leaf [200586957,200106701])) (.branch (.leaf [199878350,198728398]) (.leaf []))))) (.branch (.branch (.branch (.branch (.leaf [200635088]) (.leaf [199754449,199646929])) (.branch (.leaf []) (.leaf [202109651]))) (.branch (.branch (.leaf [199422676]) (.leaf [199918293])) (.leaf []))) (.branch (.branch (.branch (.leaf [199421656,198770392]) (.leaf [199896793,200724185])) (.branch (.leaf []) (.leaf [199648987,201968347]))) (.branch (.branch (.leaf [201911004]) (.leaf [])) (.leaf []))))) (.branch (.branch (.branch (.branch (.leaf []) (.branch (.leaf []) (.leaf [200466147]))) (.branch (.leaf []) (.branch (.leaf [202355430]) (.leaf [])))) (.branch (.branch (.branch (.leaf [199737064,199647976]) (.leaf [200807145])) (.branch (.leaf [202565354]) (.leaf [198613739,198732523]))) (.branch (.branch (.leaf [199485164]) (.leaf [199565037,201787117])) (.branch (.leaf [202122990,199720686]) (.leaf []))))) (.branch (.branch (.branch (.leaf []) (.branch (.leaf [199434994,199270130]) (.leaf []))) (.branch (.branch (.leaf []) (.leaf [202456821,201680629,202247925])) (.branch (.leaf [199302902]) (.leaf [202071799,198717175])))) (.branch (.branch (.branch (.leaf [200261368]) (.leaf [])) (.branch (.leaf [199480058]) (.leaf [198828795]))) (.branch (.branch (.leaf [201469692]) (.leaf [])) (.branch (.leaf []) (.leaf [202498815,199650047]))))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [201019136]) (.leaf [])) (.branch (.leaf []) (.leaf [200216323]))) (.branch (.branch (.leaf []) (.leaf [202125061,200315653,199951109])) (.branch (.leaf []) (.leaf [200115975,199335687,200239879,200348423])))) (.branch (.branch (.branch (.leaf [199425800]) (.leaf [])) (.branch (.leaf [199748362,198615818]) (.leaf []))) (.branch (.branch (.leaf [199686924,200104716]) (.leaf [199296781,201599757])) (.branch (.leaf [202646286]) (.leaf [201787151,199918351]))))) (.branch (.branch (.branch (.branch (.leaf []) (.leaf [202265361])) (.branch (.leaf [200245010]) (.leaf []))) (.branch (.branch (.leaf [199584532,202622740]) (.leaf [])) (.branch (.leaf [201178902,200102678,201838358,199251734]) (.leaf [199488279])))) (.branch (.branch (.branch (.leaf [200062744,200476440]) (.leaf [202734361])) (.branch (.leaf [202016538,202598170]) (.leaf [199016219]))) (.branch (.branch (.leaf [202347292]) (.leaf [199472925,198861597])) (.branch (.leaf [201313054,199454494,199515934,201281310,201476894]) (.leaf [200297247,199408415,201419551])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [200151840,201687840]) (.leaf [])) (.branch (.leaf [199400226]) (.leaf [202693411,202538787]))) (.branch (.branch (.leaf [202476324,202565412]) (.leaf [])) (.branch (.leaf [199919398]) (.leaf [])))) (.branch (.branch (.branch (.leaf [202650408]) (.leaf [])) (.branch (.leaf [199861034,201560874,198914858]) (.leaf []))) (.branch (.branch (.leaf []) (.leaf [202137389])) (.branch (.leaf [200111918]) (.leaf [202343215,198993711,200793903,200054575]))))) (.branch (.branch (.branch (.branch (.leaf [201140016]) (.leaf [202344241,200123185])) (.branch (.leaf [200260402,198744882]) (.leaf []))) (.branch (.branch (.leaf [198631220,199455540]) (.leaf [202598197])) (.leaf []))) (.branch (.branch (.branch (.leaf [201965368]) (.leaf [])) (.branch (.leaf [200843066]) (.leaf [198949691,202458939,202566459]))) (.branch (.branch (.leaf [201606972,198786876]) (.leaf [198690621,201656125,202178365,200833853])) (.branch (.leaf [200709950]) (.leaf []))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [200682304]) (.leaf [199419713,201676609])) (.branch (.leaf [201289538,202760002,202007362,200015682]) (.leaf []))) (.branch (.branch (.leaf [201117508,202590020]) (.leaf [])) (.branch (.leaf []) (.leaf [200203079,201122631])))) (.branch (.branch (.branch (.leaf [200600392,200105800]) (.leaf [198727497,199251785])) (.leaf [])) (.branch (.branch (.leaf [199438156,201706316,200053580,201578316]) (.leaf [])) (.leaf [])))) (.branch (.branch (.branch (.branch (.leaf []) (.leaf [202643281,201217873,201803601])) (.branch (.leaf [200642386]) (.leaf [198769491]))) (.branch (.branch (.leaf [200514388]) (.leaf [])) (.branch (.leaf [199466838,202538838]) (.leaf [])))) (.branch (.branch (.branch (.leaf [202487640,201794392]) (.leaf [202264409])) (.branch (.leaf []) (.leaf [199310171,202650459]))) (.branch (.branch (.leaf []) (.leaf [201525085,202470237])) (.leaf []))))) (.branch (.branch (.branch (.branch (.branch (.leaf [199995232,199818080]) (.leaf [])) (.branch (.leaf []) (.leaf [199666531]))) (.branch (.branch (.leaf []) (.leaf [198908773])) (.branch (.leaf []) (.leaf [199784295])))) (.branch (.branch (.branch (.leaf [201786216]) (.leaf [201133929])) (.branch (.leaf [198702954,200117098]) (.leaf [200364907,198738795]))) (.branch (.branch (.leaf [198697836]) (.leaf [200160109])) (.branch (.leaf [198632302]) (.leaf [202599279,199734127]))))) (.branch (.branch (.branch (.branch (.leaf [202247024]) (.leaf [201759601,200710001])) (.leaf [])) (.branch (.branch (.leaf [201852788,202072948]) (.leaf [198780789])) (.leaf []))) (.branch (.branch (.branch (.leaf []) (.leaf [201522041,200960889,199284601,199266169])) (.branch (.leaf [199649146]) (.leaf [201135995,202449787,199449467]))) (.branch (.leaf []) (.branch (.leaf [201483134,199874430,201922430]) (.leaf [])))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [200287104]) (.leaf [202220417,198878081])) (.branch (.leaf [200347522]) (.leaf [199251843]))) (.branch (.branch (.leaf [200669060,200487812]) (.leaf [198614917])) (.branch (.leaf [202571654]) (.leaf [202098567,200726407])))) (.branch (.branch (.branch (.leaf [202736520]) (.leaf [199791497])) (.branch (.leaf [201797514,200212362,199734154]) (.leaf [202683275]))) (.branch (.branch (.leaf [200907660,199908236]) (.leaf [])) (.branch (.leaf [201008014,198705038,200515470,198931342,200235918]) (.leaf [198647695]))))) (.branch (.branch (.branch (.branch (.leaf [202538896]) (.leaf [202606481])) (.branch (.leaf [202258322,202549138]) (.leaf [202328979,201416595,202263443,199921555,199697299]))) (.branch (.branch (.leaf [201486228,202151828,200726420]) (.leaf [199059349,202650517])) (.branch (.leaf [201783190]) (.leaf [199221143,200733591,199489431])))) (.branch (.branch (.branch (.leaf [198860696]) (.leaf [])) (.branch (.leaf [199252890]) (.leaf []))) (.branch (.branch (.leaf [202225564,199660444]) (.leaf [199520157])) (.branch (.leaf []) (.leaf [200472479,201911199])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [198855584,201302944,201692064]) (.leaf [202675105,200742817])) (.branch (.leaf [202002338,201658274,199734178]) (.leaf [199734179,199068579,200279971,200907683,201683875]))) (.branch (.branch (.leaf [200358820]) (.leaf [200873893,198913957])) (.branch (.leaf [201588646,199405478]) (.leaf [201993127,200571815,198626215,202539943])))) (.branch (.branch (.branch (.leaf [199193512,198745000]) (.leaf [])) (.branch (.leaf []) (.leaf [199529387,200710059]))) (.branch (.branch (.leaf [201281452,199536556,202651564]) (.leaf [200321965])) (.branch (.leaf [202693550]) (.leaf []))))) (.branch (.branch (.branch (.branch (.leaf [202011568,202224560,200522672]) (.leaf [200465329])) (.branch (.leaf [202428338,199868338,199235506]) (.leaf [202539955]))) (.branch (.branch (.leaf []) (.leaf [199704501])) (.branch (.leaf [202333110,199362486,202028982,199647158]) (.leaf [201581495])))) (.branch (.branch (.branch (.leaf []) (.leaf [198662073])) (.branch (.leaf [198871994]) (.leaf [199452603]))) (.branch (.branch (.leaf []) (.leaf [200052669])) (.branch (.leaf []) (.leaf [199219135,201203647]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [200186816]) (.leaf [200991681,198808513,201430977])) (.branch (.leaf [200711106,202456002]) (.leaf []))) (.branch (.leaf []) (.branch (.leaf []) (.leaf [202252231,200216519,198925255])))) (.branch (.branch (.branch (.leaf [201948104,199839688]) (.leaf [199085001,198846409,198940617])) (.branch (.leaf [201011146,200179658]) (.leaf [198850507]))) (.branch (.branch (.leaf [199470028]) (.leaf [202588109,198753229])) (.branch (.leaf [201119694]) (.leaf [200192975,202713039,200102863]))))) (.branch (.branch (.branch (.branch (.leaf [199194576,202654672,198724560]) (.leaf [199968721,200066001])) (.branch (.leaf [199766994]) (.leaf []))) (.branch (.branch (.leaf [201201620,201053140,199931860]) (.leaf [200329173])) (.leaf []))) (.branch (.branch (.branch (.leaf []) (.leaf [200234969,200115161,199405529])) (.branch (.leaf [198766554]) (.leaf []))) (.branch (.branch (.leaf [201899996,199734236]) (.leaf [202481629,199282653])) (.branch (.leaf []) (.leaf [200822751,200167391])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [200542176,201867232]) (.leaf [200813537])) (.branch (.leaf [201419746]) (.leaf [201145315,202503139]))) (.branch (.branch (.leaf [199164900,201105380,199080932]) (.leaf [])) (.branch (.leaf [202615782]) (.leaf [])))) (.branch (.branch (.branch (.leaf [202328040]) (.leaf [])) (.leaf [])) (.branch (.leaf []) (.branch (.leaf [198992878,201117678,199037934,200228846,199452654]) (.leaf [201783279,200570863,201783279]))))) (.branch (.branch (.branch (.branch (.leaf [200981488]) (.leaf [])) (.branch (.leaf [200214514,200413170,198637554,199730162,200252402,200054770]) (.leaf [201852915,201520115,201733107,200541171,201138163,199975923,199735283]))) (.branch (.branch (.leaf [199620596,199752692,199265268,199918580]) (.leaf [202456053])) (.branch (.leaf [201578486,202518518,199802870]) (.leaf [201986039,199657463,199326711,202244087])))) (.branch (.branch (.branch (.leaf [201458680]) (.leaf [201537529])) (.branch (.leaf [200428538,201799674]) (.leaf [201932795]))) (.branch (.branch (.leaf []) (.leaf [198695933])) (.branch (.leaf [198738942]) (.leaf [201123839,202446847,200466431,199041023])))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def l : lowValues 198602359 202762739=L := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def t : makeTrie 10 L=T := by decide +kernel

private def g0_1 : List ℕ := [0]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g0_1Hits : List ℕ := eval% g0_1.flatMap (hitRow T 198602359 202762739 0)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g0_1Eq : g0_1.flatMap (hitRow T 198602359 202762739 0)=g0_1Hits := by decide +kernel

private def hit0 : List ℕ := g0_1Hits

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def marked0 :
    ((sums ((List.range' 51 17).map (fun i => v i-v 50)) 0).filter
      (fun u => decide (u<202762739-156659319))) = g0_1 := by decide +kernel

set_option maxRecDepth 15000 in
private theorem eq0 : hitsAt T 198602359 202762739 0=hit0 := by
  unfold hitsAt hit0
  rw [filter_inactive,marked0]
  simp only [List.flatMap_append,g0_1Eq]

private def g1_1 : List ℕ := [45276490,43871672,37203299,33477028,25537138,23453329,22440941,20473950,14170520,10188008,9440473,7992556,5935227,5279118,3396769,1638935]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g1_1Hits : List ℕ := eval% g1_1.flatMap (hitRow T 198602359 202762739 1)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g1_1Eq : g1_1.flatMap (hitRow T 198602359 202762739 1)=g1_1Hits := by decide +kernel

private def hit1 : List ℕ := g1_1Hits

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def marked1 :
    ((sums ((List.range' 51 17).map (fun i => v i-v 50)) 1).filter
      (fun u => decide (u<202762739-156659319))) = g1_1 := by decide +kernel

set_option maxRecDepth 15000 in
private theorem eq1 : hitsAt T 198602359 202762739 1=hit1 := by
  unfold hitsAt hit1
  rw [filter_inactive,marked1]
  simp only [List.flatMap_append,g1_1Eq]

private def g2_1 : List ℕ := [45894270,46011088,43927279,42914891,39707658,37623849,36611461,34644470,43665036,35725146,33641337,32628949,30661958,24358528,42917501,34977611,32893802,31881414,29914423,23610993,19628481,45195855,41469584,33529694,31445885,30433497,28466506,22163076,18180564,17433029,43138526,39412255,31472365,29388556,28376168,26409177,20105747,16123235,15375700,13927783,42482417,38756146,30816256,28732447,27720059,25753068,19449638,15467126,14719591,13271674,11214345,40600068,36873797,28933907,26850098,25837710,23870719,17567289,13584777,12837242,11389325]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g2_1Hits : List ℕ := eval% g2_1.flatMap (hitRow T 198602359 202762739 2)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g2_1Eq : g2_1.flatMap (hitRow T 198602359 202762739 2)=g2_1Hits := by decide +kernel
private def g2_2 : List ℕ := [9331996,8675887,45510607,38842234,35115963,27176073,25092264,24079876,22112885,15809455,11826943,11079408,9631491,7574162,6918053,5035704]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g2_2Hits : List ℕ := eval% g2_2.flatMap (hitRow T 198602359 202762739 2)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g2_2Eq : g2_2.flatMap (hitRow T 198602359 202762739 2)=g2_2Hits := by decide +kernel

private def hit2 : List ℕ := g2_1Hits ++ g2_2Hits

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def marked2 :
    ((sums ((List.range' 51 17).map (fun i => v i-v 50)) 2).filter
      (fun u => decide (u<202762739-156659319))) = g2_1 ++ g2_2 := by decide +kernel

set_option maxRecDepth 15000 in
private theorem eq2 : hitsAt T 198602359 202762739 2=hit2 := by
  unfold hitsAt hit2
  rw [filter_inactive,marked2]
  simp only [List.flatMap_append,g2_1Eq,g2_2Eq]

private def g3_1 : List ℕ := [44832478,46051934,44084943,45165619,43081810,42069422,40102431,33799001,45616405,44604017,42637026,43717702,41633893,40621505,38654514,32351084,42970167,40886358,39873970,37906979,31603549,27621037,45642885,43559076,42546688,40579697,41660373,39576564,38564176,36597185,30293755,40912838,38829029,37816641,35849650,29546220,25563708,39464921,37381112,36368724,34401733,28098303,24115791,23368256,44986776,42902967,41890579,39923588,41004264,38920455,37908067,35941076,29637646,40256729,38172920,37160532,35193541,28890111,24907599,38808812,36725003,35712615,33745624,27442194,23459682,22712147,44691373,36751483,34667674,33655286,31688295,25384865,21402353,20654818,19206901,43104427,41020618,40008230,38041239,39121915,37038106,36025718,34058727,27755297,38374380,36290571,35278183,33311192,27007762,23025250,44866353,36926463,34842654,33830266,31863275,25559845,21577333,20829798,42809024,34869134,32785325,31772937,29805946,23502516]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g3_1Hits : List ℕ := eval% g3_1.flatMap (hitRow T 198602359 202762739 3)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g3_1Eq : g3_1.flatMap (hitRow T 198602359 202762739 3)=g3_1Hits := by decide +kernel
private def g3_2 : List ℕ := [19520004,18772469,17324552,45879186,42152915,34213025,32129216,31116828,29149837,22846407,18863895,18116360,16668443,14611114,45566214,44553826,41346593,39262784,38250396,36283405,45303971,37364081,35280272,34267884,32300893,25997463,44556436,36616546,34532737,33520349,31553358,25249928,21267416,43108519,35168629,33084820]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g3_2Hits : List ℕ := eval% g3_2.flatMap (hitRow T 198602359 202762739 3)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g3_2Eq : g3_2.flatMap (hitRow T 198602359 202762739 3)=g3_2Hits := by decide +kernel
private def g3_3 : List ℕ := [32072432,30105441,23802011,19819499,19071964,44777461,41051190,33111300,31027491,30015103,28048112,21744682,17762170,17014635,15566718,44121352,40395081,32455191,30371382,29358994,27392003,21088573,17106061]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g3_3Hits : List ℕ := eval% g3_3.flatMap (hitRow T 198602359 202762739 3)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g3_3Eq : g3_3.flatMap (hitRow T 198602359 202762739 3)=g3_3Hits := by decide +kernel
private def g3_4 : List ℕ := [16358526,14910609,12853280,42239003,38512732,30572842,28489033,27476645,25509654,19206224,15223712]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g3_4Hits : List ℕ := eval% g3_4.flatMap (hitRow T 198602359 202762739 3)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g3_4Eq : g3_4.flatMap (hitRow T 198602359 202762739 3)=g3_4Hits := by decide +kernel
private def g3_5 : List ℕ := [14476177,13028260,10970931]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g3_5Hits : List ℕ := eval% g3_5.flatMap (hitRow T 198602359 202762739 3)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g3_5Eq : g3_5.flatMap (hitRow T 198602359 202762739 3)=g3_5Hits := by decide +kernel
private def g3_6 : List ℕ := [10314822]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g3_6Hits : List ℕ := eval% g3_6.flatMap (hitRow T 198602359 202762739 3)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g3_6Eq : g3_6.flatMap (hitRow T 198602359 202762739 3)=g3_6Hits := by decide +kernel

private def hit3 : List ℕ := g3_1Hits ++ g3_2Hits ++ g3_3Hits ++ g3_4Hits ++ g3_5Hits ++ g3_6Hits

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def marked3 :
    ((sums ((List.range' 51 17).map (fun i => v i-v 50)) 3).filter
      (fun u => decide (u<202762739-156659319))) = g3_1 ++ g3_2 ++ g3_3 ++ g3_4 ++ g3_5 ++ g3_6 := by decide +kernel

set_option maxRecDepth 15000 in
private theorem eq3 : hitsAt T 198602359 202762739 3=hit3 := by
  unfold hitsAt hit3
  rw [filter_inactive,marked3]
  simp only [List.flatMap_append,g3_1Eq,g3_2Eq,g3_3Eq,g3_4Eq,g3_5Eq,g3_6Eq]

private def g4_1 : List ℕ := [41791557,46037658,39734228,44589741,38286311,45809197,43842206,37538776,33556264,45381549,39078119,45900623,43933632,37630202,45153088,43186097,36882667,32900155,45858815,44855682,43843294,41876303,35572873,44108147,43095759,41128768,34825338,30842826,44744039,42660230,41647842,39680851,33377421,29394909,28647374,45466191,43499200,37195770,46033795,45030662,44018274,42051283,35747853,44283127,43270739,41303748,35000318,31017806,45943457,43976466,45057142,42973333,41960945,39993954,33690524,44309607,42225798,41213410,39246419,32942989,28960477,42861690,40777881,39765493,37798502,31495072,27512560,26765025,45287348,43320357,44401033,42317224,41304836,39337845,33034415,43653498,41569689,40557301,38590310,32286880,28304368,42205581,40121772,39109384,37142393,30838963,26856451,26108916,40148252,38064443,37052055,35085064,28781634,24799122,24051587,22603670,45723878,44720745,43708357,41741366,35437936,44275961,45356637,43272828,42260440,40293449,33990019,44609102,42525293,41512905,39545914,33242484,29259972,45198011,44185623,42218632,43299308,41215499,40203111,38236120,31932690,42551773,40467964,39455576,37488585,31185155,27202643,41103856,39020047,38007659,36040668,29737238,25754726,25007191,44541902,43529514,41562523,42643199,40559390,39547002,37580011,31276581,41895664,39811855,38799467,36832476,30529046,26546534,40447747,38363938,37351550,35384559,29081129,25098617,24351082,38390418,36306609,35294221,33327230,27023800,23041288,22293753,20845836,44743362,42659553,41647165,39680174,40760850,38677041,37664653,35697662,29394232,40013315,37929506,36917118,34950127,28646697,24664185,38565398,36481589,35469201,33502210,27198780,23216268,22468733,44447959,36508069,34424260,33411872,31444881,25141451,21158939,20411404,18963487,43791850,35851960,33768151,32755763,30788772,24485342,20502830,19755295]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g4_1Hits : List ℕ := eval% g4_1.flatMap (hitRow T 198602359 202762739 4)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g4_1Eq : g4_1.flatMap (hitRow T 198602359 202762739 4)=g4_1Hits := by decide +kernel
private def g4_2 : List ℕ := [18307378,16250049]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g4_2Hits : List ℕ := eval% g4_2.flatMap (hitRow T 198602359 202762739 4)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g4_2Eq : g4_2.flatMap (hitRow T 198602359 202762739 4)=g4_2Hits := by decide +kernel

private def hit4 : List ℕ := g4_1Hits ++ g4_2Hits

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def marked4 :
    ((sums ((List.range' 51 17).map (fun i => v i-v 50)) 4).filter
      (fun u => decide (u<202762739-156659319))) = g4_1 ++ g4_2 := by decide +kernel

set_option maxRecDepth 15000 in
private theorem eq4 : hitsAt T 198602359 202762739 4=hit4 := by
  unfold hitsAt hit4
  rw [filter_inactive,marked4]
  simp only [List.flatMap_append,g4_1Eq,g4_2Eq]

private def g5_1 : List ℕ := [45013346,43565429,42817894,38835382,45188326,43130997,41683080,40935545,36953033,42474888,41026971,40279436,36296924,45273072,38969642,44525537,38222107,34239595,46056999,45044611,43077620,36774190,32791678,32044143,43430492,41373163,39925246,45481141,39177711,35195199,40717054,45572567,39269137,44825032,38521602,34539090,45482229,43515238,37211808,45747082,44734694,42767703,36464273,32481761,44299165,43286777,41319786,35016356,31033844,30286309,45138135,38834705,45657209,43690218,37386788,45922062,44909674,42942683,36639253,32656741,45615401,44612268,43599880,41632889,35329459,45948542,43864733,42852345,40885354,34581924,30599412,44500625,42416816,41404428,39437437,33134007,29151495,28403960,44959292,46039968,43956159,42943771,40976780,34673350,45292433,43208624,42196236,40229245,33925815,29943303,43844516,41760707,40748319,38781328,32477898,28495386,27747851,41787187,39703378,38690990,36723999,30420569,26438057,25690522,24242605]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g5_1Hits : List ℕ := eval% g5_1.flatMap (hitRow T 198602359 202762739 5)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def g5_1Eq : g5_1.flatMap (hitRow T 198602359 202762739 5)=g5_1Hits := by decide +kernel

private def hit5 : List ℕ := g5_1Hits

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def marked5 :
    ((sums ((List.range' 51 17).map (fun i => v i-v 50)) 5).filter
      (fun u => decide (u<202762739-156659319))) = g5_1 := by decide +kernel

set_option maxRecDepth 15000 in
private theorem eq5 : hitsAt T 198602359 202762739 5=hit5 := by
  unfold hitsAt hit5
  rw [filter_inactive,marked5]
  simp only [List.flatMap_append,g5_1Eq]

private def H : List ℕ := [hit0,hit1,hit2,hit3,hit4,hit5].flatten
private theorem hit_eq : hits T 198602359 202762739=H := by
  unfold hits H
  rw [List.flatMap_def,show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.map_cons,List.map_nil,eq0,eq1,eq2,eq3,eq4,eq5]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def lowTally : tally 12 L=1473 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hitTally : tally 12 H=21 := by decide +kernel

set_option maxRecDepth 8000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  have numeric := page_result 198602359 202762739 1473 21 1452 L H T (by decide)
    l t hit_eq lowTally hitTally (by decide)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1
  refine (congrArg Finset.card ?_).trans numeric
  apply Finset.ext
  intro q
  simp only [mem_filter] <;> rfl

end Sparse148Arithmetic

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := Sparse148Arithmetic.answer
