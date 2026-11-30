import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def L : List ℕ := eval% lowValues 190213751 194529437
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def T : PointTrie := (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [191749120]) (.leaf [193357825,193163265,190244865,190354433])) (.branch (.leaf [190556162,191992834,192728066]) (.leaf [194163715]))) (.branch (.leaf []) (.branch (.leaf [191525894,194416646,192943110]) (.leaf [193734663])))) (.branch (.branch (.branch (.leaf [192903176,192837640,192021512]) (.leaf [190557193])) (.branch (.leaf [193002506]) (.leaf [193012747]))) (.branch (.branch (.leaf [191306764]) (.leaf [191078413,191095821])) (.branch (.leaf [192742414,191295502,192735246,193531918,193641486]) (.leaf [194445327,191596559]))))) (.branch (.branch (.branch (.branch (.leaf [192900112]) (.leaf [191908881])) (.branch (.leaf [192804882,192063506]) (.leaf []))) (.branch (.branch (.leaf [191088660]) (.leaf [192238613])) (.branch (.leaf [191737878]) (.leaf [191525911])))) (.branch (.branch (.branch (.leaf [192049176,192702488]) (.leaf [192710681])) (.branch (.leaf [191490074]) (.leaf [193704987,193461275,192573467]))) (.branch (.branch (.leaf []) (.leaf [192043037,192751645,192498717,191526941])) (.branch (.leaf [190440478,191565854]) (.leaf [192663583,191508511])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [191730720]) (.leaf [194375713,193973281,191673377])) (.branch (.leaf [193250338,191839266]) (.leaf [193072163,190256163]))) (.branch (.branch (.leaf [192154660]) (.leaf [])) (.branch (.leaf []) (.leaf [190819367,193192999,192465959])))) (.branch (.branch (.branch (.leaf [192187432,191533096]) (.leaf [190930985,194176041,191162409,190245929,192805929,191475753])) (.branch (.leaf []) (.leaf [191327275,191788075]))) (.branch (.branch (.leaf [192106540]) (.leaf [190658605,191581229])) (.branch (.leaf [194025518]) (.leaf [193880111,192703535]))))) (.branch (.branch (.branch (.branch (.leaf [194203696,193543216]) (.leaf [191607857,193042481])) (.branch (.leaf []) (.leaf [191129651]))) (.branch (.branch (.leaf [194426932,190354484]) (.leaf [])) (.branch (.leaf [194449462,191956022]) (.leaf [])))) (.branch (.branch (.branch (.leaf [192054328]) (.leaf [191821881,192943161])) (.branch (.leaf [192219194]) (.leaf [192721979]))) (.branch (.branch (.leaf [190991420,191436860]) (.leaf [])) (.branch (.leaf [192467006]) (.leaf [194399295,191534143]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [191476800,194416704]) (.leaf [193641537])) (.branch (.leaf [193791042,192096322,191770690,192021570]) (.leaf [191257667,191503427]))) (.branch (.branch (.leaf [192261188,193257540,191908932]) (.leaf [193489989,191721541,193200197])) (.branch (.leaf [190827590]) (.leaf [])))) (.branch (.branch (.branch (.leaf [192266312,192921672]) (.leaf [193818697])) (.branch (.leaf [191170634,191130698]) (.leaf [193798219,190886987]))) (.branch (.branch (.leaf [192063564,194463820]) (.leaf [194056269])) (.branch (.leaf [192521294]) (.leaf [192710735,191571023]))))) (.branch (.branch (.branch (.branch (.leaf [190719056,194405456]) (.leaf [193707089])) (.branch (.leaf [193031250]) (.leaf [194114643]))) (.branch (.branch (.leaf [193845332,191637588]) (.leaf [])) (.branch (.leaf [191586390]) (.leaf [194417751,191944791,192154711])))) (.branch (.branch (.branch (.leaf [193028184,193734744]) (.leaf [192022617])) (.branch (.leaf [191486042]) (.leaf [191797339,191833179]))) (.branch (.branch (.leaf []) (.leaf [191614045])) (.branch (.leaf [193746014,190981214,191487070]) (.leaf [192747615,191778911])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [190710880]) (.leaf [190600289,194323553,193887329,194102369])) (.branch (.leaf []) (.leaf [192064611]))) (.branch (.branch (.leaf [190387300,191781988,191186020]) (.leaf [190770277,193179749])) (.branch (.leaf [190549094,190552166]) (.leaf [191581287])))) (.branch (.branch (.branch (.leaf [193788008]) (.leaf [191061097,193149033,192975977])) (.branch (.leaf []) (.leaf [194268267,193140843]))) (.branch (.branch (.leaf []) (.leaf [193997933])) (.branch (.leaf [193543278,192062574,190354542]) (.leaf []))))) (.branch (.branch (.branch (.branch (.leaf [192105584,191323248,191559792]) (.leaf [192643185,192717937,193674353])) (.branch (.leaf [194057330,192660594]) (.leaf [194263155,193839219,192943219]))) (.branch (.branch (.leaf [192231540,191941748]) (.leaf [190807157])) (.branch (.leaf [191866998,192106614,193852534]) (.leaf [191946871,191894647,193795191])))) (.branch (.branch (.branch (.leaf [191433848,193176696]) (.leaf [190325881])) (.branch (.leaf []) (.leaf [190889083,193641595]))) (.branch (.branch (.leaf [192065660,191497340,193162364]) (.leaf [])) (.branch (.leaf [191582334,191908990]) (.leaf [194463871,191475839])))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [192239744,191924352,192559232]) (.leaf [])) (.branch (.leaf []) (.leaf [192979075,193173635,193305731]))) (.branch (.branch (.leaf [193707140]) (.leaf [193989765,190355589])) (.branch (.leaf [193612934]) (.leaf [190783623,191677575,190777479,192187527,191305863,191637639])))) (.branch (.branch (.branch (.leaf [190720136,190241928]) (.leaf [193071241,192352393])) (.branch (.leaf [192944266]) (.leaf [190638219,193206411,193734795]))) (.branch (.branch (.leaf [191737996,192203916]) (.leaf [])) (.branch (.leaf []) (.leaf [193382543]))))) (.branch (.branch (.branch (.branch (.leaf [190444688,194341008]) (.leaf [192600209,192791697,192154769,191487121])) (.branch (.leaf [194042002,193642642]) (.leaf [193374355,193896595,192048275]))) (.branch (.branch (.leaf [192810132,194064532]) (.leaf [193248405,191910037,194007189,193528981])) (.branch (.leaf [193171606,191593622]) (.leaf [])))) (.branch (.branch (.branch (.leaf [192287896,192834712]) (.leaf [191901849])) (.branch (.leaf [194383002,193633434,191844506]) (.leaf []))) (.branch (.branch (.leaf [193323164,193972380]) (.leaf [])) (.branch (.leaf [193173662]) (.leaf [193661087])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [193333408,192707744]) (.leaf [191265953,192236705])) (.branch (.leaf []) (.leaf [192389283,192186531]))) (.branch (.branch (.leaf [191498404]) (.leaf [190690469,191599781])) (.leaf []))) (.branch (.branch (.branch (.leaf [194348200,192155816]) (.leaf [190440617,191317161,194024617])) (.branch (.leaf [193879210]) (.leaf [191307947,193994923]))) (.branch (.branch (.leaf []) (.leaf [193879213])) (.branch (.leaf []) (.leaf [194496687]))))) (.branch (.branch (.branch (.branch (.leaf [190690480,192766128,190241968]) (.leaf [191902897])) (.branch (.leaf [191225010,193783986,191475890]) (.leaf [192390323,192559283]))) (.branch (.branch (.leaf [194472116,193739956,193038516]) (.leaf [193900725,192059573])) (.branch (.leaf [190326966,193904822]) (.leaf [191670455])))) (.branch (.branch (.branch (.leaf [191026360,193178808]) (.leaf [190835897,191835321,191952057,193121465,194463929])) (.branch (.leaf [190271674,191851706]) (.leaf [193413307,193767611,190241979]))) (.branch (.branch (.leaf [190542012,194128060]) (.leaf [192432317,193932477])) (.branch (.leaf [193983678,193707198]) (.leaf []))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [192274624,191818944]) (.leaf [191787201,191519937,191637697])) (.branch (.leaf [192867522,190305474,193820866]) (.leaf [191684803,191432899]))) (.branch (.branch (.leaf [191002820]) (.leaf [192197829,193734853])) (.branch (.leaf [190825670]) (.leaf [193093831])))) (.branch (.branch (.branch (.leaf [191202504,193529032]) (.leaf [193485001,191245513,191593673,191767753])) (.branch (.leaf [192531658,191499466]) (.leaf [194035915,191487179]))) (.branch (.branch (.leaf [194228428,193890508]) (.leaf [193066189])) (.branch (.leaf [194422990]) (.leaf [192356559,190368975]))))) (.branch (.branch (.branch (.branch (.leaf [194464976]) (.leaf [191166673])) (.branch (.leaf [192187602,193667282,191567058]) (.leaf [192963795,194112723,192707795]))) (.branch (.branch (.leaf [193791188,192855252]) (.leaf [191758549,193708245,193733845])) (.branch (.leaf []) (.leaf [193970391,191254743])))) (.branch (.branch (.branch (.leaf [191950040,191638744]) (.leaf [])) (.branch (.leaf [192885978,193339610,192752858]) (.leaf [191108315,193628379]))) (.branch (.branch (.leaf [193709276,193735900]) (.leaf [194251997,191153373,193362141])) (.branch (.leaf []) (.leaf [194474207,190723295,191185119])))))) (.branch (.branch (.branch (.branch (.branch (.leaf []) (.leaf [192858337,191482081,191483105])) (.branch (.leaf [192727266,191488226,191508706]) (.leaf [191794403,192592099]))) (.branch (.branch (.leaf [193311972,191940836,191673572,191737060]) (.leaf [194288869,192836837,192756965])) (.branch (.leaf [194031846,191771878]) (.leaf [193211623])))) (.branch (.branch (.branch (.leaf []) (.leaf [192516329])) (.branch (.leaf [194440426,191583466]) (.leaf [190274795,191526123]))) (.branch (.branch (.leaf [194010348,191475948]) (.leaf [193600749,190439661,192559341])) (.branch (.leaf [194279662,191390958]) (.leaf [192277743]))))) (.branch (.branch (.branch (.branch (.leaf [191399152]) (.leaf [193084657,194004209])) (.branch (.leaf [193629426,192514290]) (.leaf [191818995]))) (.branch (.branch (.leaf [192972020,193243380]) (.leaf [192418037,191180021,190242037])) (.branch (.leaf [192862454]) (.leaf [193226999,192805111])))) (.branch (.branch (.branch (.leaf [194113784,194321656,193561848]) (.leaf [194465017,192553209,191626489])) (.branch (.leaf [193324282,193726714]) (.leaf [193692923,194438395,191791355,191923451]))) (.branch (.branch (.leaf [192760060,191767804]) (.leaf [193739005,192282877,192702717])) (.branch (.leaf []) (.leaf [191386879]))))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf []) (.leaf [192366849,191196417])) (.branch (.leaf [194010370,192652546,192523522,194467074,193529090]) (.leaf [191783171,192740611,191493379,191476995,191593731,193159427]))) (.branch (.branch (.leaf [192071940,192560388]) (.leaf [192414981,191721733,191216901,192905477])) (.branch (.leaf []) (.leaf [192356615,192324871])))) (.branch (.branch (.branch (.leaf [190355720,194490632,193200392]) (.leaf [194283785,194345225])) (.branch (.leaf [192822538]) (.leaf [192129291,192523531]))) (.branch (.branch (.leaf [190490892,190243084,192466188]) (.leaf [191533325,192707853])) (.branch (.leaf [193554702,192113934,191302926]) (.leaf [193957135]))))) (.branch (.branch (.branch (.branch (.leaf [193350928]) (.leaf [191366417,193204497])) (.branch (.leaf []) (.leaf [190888211,193839379]))) (.branch (.branch (.leaf [192701716,194053396,190258452,192672020,191483156]) (.leaf [])) (.branch (.leaf [193248534]) (.leaf [192029975,191187223])))) (.branch (.branch (.branch (.leaf [191129880]) (.leaf [191400217,190261529,193806617,193530137])) (.branch (.leaf [190433562,193478938,190763290,193392922,191594778,192045338]) (.leaf [190610715,192267547]))) (.branch (.branch (.leaf []) (.leaf [191934749])) (.branch (.leaf []) (.leaf [193318175])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [193290528,190882080]) (.leaf [193800481,194105633])) (.branch (.leaf [193253666,193303842,191842594,193960226]) (.leaf [191851811,193969443]))) (.branch (.branch (.leaf [194474276,192708900]) (.leaf [193012005,192016677,194416933])) (.branch (.leaf [192079142]) (.leaf [191449383,192021799])))) (.branch (.branch (.branch (.leaf [191471912]) (.leaf [190615849,191631657])) (.branch (.leaf [194167082,190731562,192183594]) (.leaf [194172203,190241067]))) (.branch (.branch (.leaf [191800620]) (.leaf [194169133,191819053])) (.branch (.leaf [193204526,191965486]) (.leaf [193053999,194075951]))))) (.branch (.branch (.branch (.branch (.leaf [192121136,190404912,194021680]) (.leaf [191675697,192063793,193876273])) (.branch (.leaf [191227186,192006450]) (.leaf [192589107]))) (.branch (.branch (.leaf []) (.leaf [192910645,192993589,191183157,192660789])) (.branch (.leaf [193744182,194103606,193902902,191767862,193159478]) (.leaf [194018615])))) (.branch (.branch (.branch (.leaf []) (.leaf [192737593,192170297])) (.branch (.leaf [190883130,193795386]) (.leaf [194403643,191717691,192808251,193034555]))) (.branch (.branch (.leaf [191855932]) (.leaf [191199549,194412861,193691965])) (.branch (.leaf [191651134,191431998]) (.leaf []))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [190441792,191959360,191948096]) (.leaf [194272577,191302977])) (.branch (.leaf [193336642,191581506]) (.leaf []))) (.branch (.branch (.leaf [191515972,191820100]) (.leaf [191660357,192565573,191498565])) (.branch (.leaf [191141190,191680838]) (.leaf [194170183])))) (.branch (.branch (.leaf []) (.branch (.leaf [194142538,192609610,192571722]) (.leaf [192192843,191638859,190720331]))) (.branch (.branch (.leaf [191803724,193238348,192416076,192778572,191165772,191581516]) (.leaf [190252365,191768909,192045389])) (.branch (.leaf [191205710,194277710,191483214]) (.leaf []))))) (.branch (.branch (.branch (.branch (.leaf []) (.leaf [193283409,193913169])) (.branch (.leaf [193135954,190412114]) (.leaf [192205139,190354771]))) (.branch (.branch (.leaf [192713044]) (.leaf [193475925])) (.branch (.leaf [193933654,191235414,193969494]) (.leaf [192986455,191266135,193000791])))) (.branch (.branch (.branch (.leaf [194007384,192943448]) (.leaf [194423129,191563097])) (.branch (.leaf [192940378,192941402,192389466]) (.leaf [193132891]))) (.branch (.branch (.leaf [190546268]) (.leaf [192345437,191844701,192183645])) (.branch (.leaf [190744926,192928094]) (.leaf [193484127,193699167])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [190606688,191443296,193641824]) (.leaf [192773473,192899425])) (.branch (.leaf [192597346,190838114,191966562]) (.leaf [193749347,194522467,191909219,194021731]))) (.branch (.branch (.leaf [193876324]) (.leaf [190673253,193381733,192127333,191484261])) (.branch (.leaf [190611814,193733990,190588262,190610790,193192294,191182182]) (.leaf [191509863])))) (.branch (.branch (.branch (.leaf [191067496,193357160,191479144]) (.leaf [191168873])) (.branch (.leaf [191538538,190924138,193295722,193207658]) (.leaf [193469803,193803627,191428971]))) (.branch (.branch (.leaf [190900588]) (.leaf [191563117,193895789])) (.branch (.leaf [190244206,191177070]) (.leaf [191564143,194125167,192169327]))))) (.branch (.branch (.branch (.branch (.leaf [193546608,193159536]) (.leaf [194393457,193489265,191335793])) (.branch (.leaf [194026866]) (.leaf [193897843,191500659,192004467]))) (.branch (.branch (.leaf [190814580,193145204,191962484]) (.leaf [194217333,192212341])) (.branch (.leaf [190942582,192154998]) (.leaf [193745271])))) (.branch (.branch (.branch (.leaf []) (.leaf [191671673,194187641,193968505])) (.branch (.leaf []) (.leaf [190227835,193531259,194514299,191303035]))) (.branch (.branch (.leaf [192455036,191899004,193121660]) (.leaf [194205053,192078205])) (.branch (.leaf [191145342,193076606,191492478]) (.leaf [192243071])))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [191808896,193996160,193757568]) (.leaf [191254913])) (.branch (.leaf [191920514]) (.leaf [194229635,191688067]))) (.branch (.branch (.leaf [192945540]) (.leaf [191793541])) (.branch (.leaf [192497030,194002310,191748486]) (.leaf [191575431,193785223,193160583,192045447])))) (.branch (.branch (.branch (.leaf [192074120,194167176]) (.leaf [])) (.branch (.leaf [192123274,190707082]) (.leaf []))) (.branch (.branch (.leaf []) (.leaf [190713229,191467917,192216461,191537549])) (.branch (.leaf []) (.leaf [191462799,192700815,192381327,192967055]))))) (.branch (.branch (.branch (.branch (.leaf [193969552]) (.leaf [190931345,190460305])) (.branch (.leaf [191304082]) (.leaf [193239443,194054547]))) (.branch (.branch (.leaf [193909140]) (.leaf [192166293,194219413,192864661])) (.branch (.leaf [192322966,194074006,193048982]) (.leaf [192441751,192668055,192183703])))) (.branch (.branch (.branch (.leaf [192984472,190433688,193734040]) (.leaf [194350489,192742809,192816537,191182233])) (.branch (.leaf []) (.leaf [191479195]))) (.branch (.branch (.leaf [193802652]) (.leaf [191822237,191898013,194521501,194021789])) (.branch (.leaf [192488862,192187806,193747358,192046494,194464158,193876382]) (.leaf [193051039,192714143])))))) (.branch (.branch (.branch (.branch (.branch (.leaf []) (.leaf [192014753])) (.branch (.leaf [194299298,193764770]) (.leaf [192689571,190322083,193707427]))) (.branch (.branch (.leaf [192628132,191964580]) (.leaf [193598885,191695269])) (.branch (.leaf [192718246,191637926]) (.leaf [192154023,192136615,193970599,191737255])))) (.branch (.branch (.branch (.leaf [190788008,192820648]) (.leaf [193752489,193792425])) (.branch (.leaf [193735082]) (.leaf [190679467,191631787]))) (.branch (.branch (.leaf []) (.leaf [193376685,190727597])) (.branch (.leaf [192477614,192184750,191526318]) (.leaf [193851823,192609711,191544751]))))) (.branch (.branch (.branch (.branch (.leaf [190503344,191291824,191487408]) (.leaf [])) (.branch (.leaf [190238130]) (.leaf [190300595,191971763,190335411]))) (.branch (.branch (.leaf [190548404,190499252,192260532,194022836]) (.leaf [193783221,194075061,193877429,191920565])) (.branch (.leaf [191513014,193033654]) (.leaf [190292407])))) (.branch (.branch (.leaf []) (.branch (.leaf [191141306,194014650,192805306]) (.leaf [193888699,191033787,191947195]))) (.branch (.branch (.leaf [194253244]) (.leaf [193790397,191579581])) (.branch (.leaf [192893374,191855038]) (.leaf [193263039,191812031,191027647,192183743,191851967]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [193622464,192702912]) (.leaf [193786305])) (.branch (.leaf []) (.leaf [194178499,194280899]))) (.branch (.branch (.leaf [190763460,191246788,193579460]) (.leaf [191644101,191429061])) (.branch (.leaf [194295238]) (.leaf [190329287,194428359])))) (.branch (.branch (.branch (.leaf [194320840,192969160]) (.leaf [191469001,192225737,191215049,192033225])) (.branch (.leaf []) (.leaf [192588235,191379915,191512011]))) (.branch (.branch (.leaf [191495628]) (.leaf [191997389,191631821,194322893,191676877])) (.branch (.leaf [194402766,190378446]) (.leaf [192758223,192466383]))))) (.branch (.branch (.branch (.branch (.leaf [193549776,191533520]) (.leaf [192923089,192616913,191476177])) (.branch (.leaf [193623506,192559570]) (.leaf [192075219,191182291,191162835]))) (.branch (.branch (.leaf [191562196]) (.leaf [191479253])) (.branch (.leaf [192730582]) (.leaf [192820695])))) (.branch (.branch (.branch (.leaf [193044952]) (.leaf [190299609])) (.branch (.leaf [190242266]) (.leaf [191130075]))) (.branch (.branch (.leaf [191227356,192744924,192213468]) (.leaf [191958493])) (.branch (.leaf [192141790,193128926]) (.leaf [])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [190549472]) (.leaf [193934817,193528289,193812961])) (.branch (.leaf [192130530]) (.leaf [192783843,191478243]))) (.branch (.branch (.leaf [191341028,191743460]) (.leaf [194519525,191953381,190238181])) (.branch (.leaf [192250342,192584166,193586662]) (.leaf [193834471,192118247,191651303,193529319])))) (.branch (.branch (.branch (.leaf [192080360,193840616,194417128,191593960]) (.leaf [])) (.branch (.leaf [191183338,192021994]) (.leaf [193105387,190516715]))) (.branch (.branch (.leaf [191671788,191480300]) (.leaf [])) (.branch (.leaf [191592942]) (.leaf [190431727,191869423,191920623]))))) (.branch (.branch (.branch (.branch (.leaf [193105392]) (.leaf [192685553,193183217,192029169,192765425,193203697])) (.branch (.leaf [191247858,192708082]) (.leaf [190388723,190788083]))) (.branch (.branch (.leaf [192063988]) (.leaf [193147381,190366197])) (.branch (.leaf [191573494]) (.leaf [])))) (.branch (.branch (.branch (.leaf [194140664,192414200,193803768,191818232,191429112]) (.leaf [193146361])) (.branch (.leaf [192954874,193741306]) (.leaf [192071163]))) (.branch (.branch (.leaf []) (.leaf [191797757,190830077])) (.branch (.leaf []) (.leaf [194168319,191495679])))))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [194075136]) (.leaf [194003457,193562113,193046017,194338305,192139777])) (.branch (.leaf [193653250]) (.leaf []))) (.branch (.branch (.leaf [190729732]) (.leaf [191920645,191489541])) (.branch (.leaf [191921670,191162886]) (.leaf [192315911,191084039])))) (.branch (.branch (.branch (.leaf [192552456]) (.leaf [190245385,194464265,191744521])) (.branch (.leaf [192994826,194117130]) (.leaf [194386443,193253899,192181771]))) (.branch (.branch (.leaf [192545292]) (.leaf [])) (.branch (.leaf [194390542,192316942]) (.leaf [190739983,194245135,191581711]))))) (.branch (.branch (.branch (.branch (.leaf [190349840,192665104,191533584]) (.leaf [191876625])) (.branch (.leaf [194414098,191819282]) (.leaf [191477267]))) (.branch (.branch (.leaf []) (.leaf [192025109,193354261,193295893,193499669,190270997])) (.branch (.leaf [190354966,191478294]) (.leaf [191438359,190435863])))) (.branch (.branch (.branch (.leaf [190347800,192166424]) (.leaf [])) (.branch (.leaf [191825434]) (.leaf [192943643,191768091]))) (.branch (.branch (.leaf [192053788,194027036,192812572]) (.leaf [])) (.branch (.leaf [192664094]) (.leaf [190238239])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [193508896]) (.leaf [])) (.branch (.leaf [192710178]) (.leaf [193798691,193642019]))) (.branch (.branch (.leaf [191709732]) (.leaf [193634853])) (.branch (.leaf [190232102,191699494,191909414]) (.leaf [193822247,190507559,192992807])))) (.branch (.branch (.branch (.leaf [191461928]) (.leaf [])) (.branch (.leaf [191626794]) (.leaf [192365099,193420843]))) (.branch (.branch (.leaf [193883692,192408108]) (.leaf [194316845,190472749])) (.branch (.leaf [194460206,193114670]) (.leaf [190596655,193471023,190675503,191528495]))))) (.branch (.branch (.branch (.branch (.leaf [192813616]) (.leaf [191693361,192473649])) (.branch (.leaf [193061426,193209906,191540786,191429170]) (.leaf [192028211,191483443]))) (.branch (.branch (.leaf [192159284,192313908,190723636]) (.leaf [192407093])) (.branch (.leaf [191564342,191195702,190239286]) (.leaf [])))) (.branch (.branch (.branch (.leaf [192294456,191360568,191489592]) (.leaf [192155193,191495737])) (.branch (.leaf [193238586,193759802]) (.leaf [193869371]))) (.branch (.branch (.leaf [194175548,193962556]) (.leaf [192027197,191353405,191137341,193030717])) (.branch (.leaf [191344190,192355902]) (.leaf [192435775,193713727]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [194075200,192339520,194475584,191162944]) (.leaf [194010689])) (.branch (.leaf [192380482,190921282,192306754,193897026,191944258]) (.leaf [193558083]))) (.branch (.branch (.leaf [191597124,190958148,194386500,191551044]) (.leaf [193718853])) (.branch (.leaf [191848006,191511110]) (.leaf [193141319])))) (.branch (.branch (.branch (.leaf [191649352,191675976]) (.leaf [192095817,191430217])) (.branch (.leaf [194424394]) (.leaf [194230859]))) (.branch (.branch (.leaf [193746508,192029260]) (.leaf [])) (.branch (.leaf []) (.leaf [192221775,192529999,194208335]))))) (.branch (.branch (.branch (.branch (.leaf [192272976,191924816,191496784,191478352]) (.leaf [193128017])) (.branch (.leaf [192445010,194019922]) (.leaf [190770771,190277203]))) (.branch (.branch (.leaf [193217108]) (.leaf [190932565,193220181,193159765])) (.branch (.leaf [192071254]) (.leaf [191163991])))) (.branch (.branch (.branch (.leaf [194283096]) (.leaf [194137689,191873625,192234073])) (.branch (.leaf [193573466,193387098]) (.leaf [191231579,194452059,193272411,191559259]))) (.branch (.branch (.leaf [193286748]) (.leaf [])) (.branch (.leaf [193014366]) (.leaf [191360607,194072159])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [193713760,192289376,193926752,191303264]) (.leaf [190549601,194464353])) (.branch (.leaf [194056802]) (.leaf []))) (.branch (.branch (.leaf [193985124]) (.leaf [193235557,193124965])) (.branch (.leaf [193244774,193707622]) (.leaf [192252519,191479399])))) (.branch (.branch (.branch (.leaf [191522408]) (.leaf [191638121])) (.branch (.leaf [192992874,192721514,191687274]) (.leaf [193410667,192103019]))) (.branch (.branch (.leaf [193202796,192045676]) (.leaf [193933933,193735277])) (.branch (.leaf [193705582,193705582]) (.leaf []))))) (.branch (.branch (.branch (.branch (.leaf [191689328,192201328,193030768]) (.leaf [191588977])) (.branch (.leaf [190404210,191489650]) (.leaf [191017587,191487603]))) (.branch (.branch (.leaf [191073908,194027124,192570996]) (.leaf [191994485,193969781,191944309])) (.branch (.leaf []) (.leaf [193250935,194244215])))) (.branch (.branch (.branch (.leaf [190824056,193747576,190362232]) (.leaf [191849081])) (.branch (.leaf [192498298]) (.leaf [192241275]))) (.branch (.branch (.leaf [190253692,192183932]) (.leaf [190930557,193825405,192950909])) (.branch (.leaf [192813694]) (.leaf [193691263])))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [191284864,191755904]) (.leaf [194079361,193737345])) (.branch (.leaf [190748290,193933954,192680578,194022018]) (.leaf [190620291,192447107,191891075,193876611]))) (.branch (.branch (.leaf [193228420,193853060]) (.leaf [194235013,193767045,192591493,193649285])) (.branch (.leaf [194082438]) (.leaf [193815175])))) (.branch (.branch (.branch (.leaf [191916680]) (.leaf [193540745,191490697])) (.branch (.leaf [191446666,192870026,191605386]) (.leaf [192769675]))) (.branch (.branch (.leaf [194503308]) (.leaf [])) (.branch (.leaf [194515598,191443598,193214094,191559310]) (.leaf [192633487]))))) (.branch (.branch (.branch (.branch (.leaf [190606992,191740560]) (.leaf [])) (.branch (.leaf []) (.leaf [193265299]))) (.branch (.branch (.leaf [192719508]) (.leaf [194064021,192729749,191232661,192559765])) (.branch (.leaf [192727702]) (.leaf [191529623])))) (.branch (.branch (.branch (.leaf [191855256,190740120]) (.leaf [192663193])) (.branch (.leaf []) (.leaf [192162459]))) (.branch (.branch (.leaf [194422428]) (.leaf [190712477,190242461,191475357])) (.branch (.leaf [193960606,191325854,191408798,193797790]) (.leaf [192771743])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [191223456,193063584]) (.leaf [])) (.branch (.leaf [193228450]) (.leaf [191370915,191797923,192808611]))) (.branch (.branch (.leaf []) (.leaf [193475237,191977125,194027173])) (.branch (.leaf [194464422]) (.leaf [192409255,192141991])))) (.branch (.branch (.branch (.leaf [194239144,190910120]) (.leaf [191279785,192706217])) (.branch (.leaf [192770730,193593002,192181930,191981226,192151210,191864490,193529514,193030826]) (.leaf [191228587,191594155]))) (.branch (.branch (.leaf [193694380,192677548]) (.leaf [])) (.branch (.leaf []) (.leaf [191970991,193944239,190722735,191944367]))))) (.branch (.branch (.branch (.branch (.leaf []) (.leaf [191531697,191970993])) (.branch (.leaf [193469106]) (.leaf [192688819,191998643,191930035,194075315]))) (.branch (.branch (.leaf [190360244,191830708]) (.leaf [191736501,192708277])) (.branch (.leaf [191350454,193513142,193791670]) (.leaf [191239863])))) (.branch (.branch (.branch (.leaf [192469688,191182520]) (.leaf [191636153,191536825])) (.branch (.leaf [192289466,191479482]) (.leaf [190846651,192674491]))) (.branch (.branch (.leaf [194009788]) (.leaf [193838781,191779517])) (.branch (.leaf [194211518,191592126]) (.leaf []))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [194127552,191756992,193809088]) (.leaf [194087617,192007873,192478913,193647297,193982145,191847105,193031873])) (.branch (.leaf []) (.leaf [193147587,194471619]))) (.branch (.branch (.leaf [191133380]) (.leaf [192003781])) (.branch (.leaf [193651398,191945414]) (.leaf [])))) (.branch (.branch (.branch (.leaf [191982280,193714888,191559368]) (.leaf [193141449])) (.branch (.leaf [194403018]) (.leaf [193668811,191645387]))) (.branch (.branch (.leaf [192826060]) (.leaf [193381069,191508173])) (.branch (.leaf [194349774]) (.leaf [192665295,194123471,193742543,191673039]))))) (.branch (.branch (.branch (.branch (.leaf [190423760]) (.leaf [190757585,191728337,192617169,190734033,194420433])) (.branch (.leaf []) (.leaf [191978195,192025299]))) (.branch (.branch (.leaf [192724692,191920852]) (.leaf [191494869,191819477])) (.branch (.leaf [194329302,192902870]) (.leaf [194455255,191475415])))) (.branch (.branch (.branch (.leaf [193067736,194309848]) (.leaf [])) (.branch (.leaf [190499546]) (.leaf [191770331]))) (.branch (.branch (.leaf [194128604]) (.leaf [192067293])) (.branch (.leaf [194021086,191768286]) (.leaf [192851679,191560415])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [191933152,192003808,193124064]) (.leaf [194125537,190288609])) (.branch (.leaf []) (.leaf [193305315,191858403]))) (.branch (.branch (.leaf [192862948,193283812]) (.leaf [193753829])) (.leaf []))) (.branch (.branch (.branch (.leaf []) (.leaf [192881385])) (.branch (.leaf []) (.leaf [190450411,193872619]))) (.branch (.branch (.leaf [191937260]) (.leaf [192466669,191690477,193321709])) (.branch (.leaf [191476462]) (.leaf []))))) (.branch (.branch (.branch (.branch (.leaf []) (.leaf [193342193])) (.branch (.leaf []) (.leaf [192830195,194215667,191465203,193199859]))) (.branch (.branch (.leaf [192677620,193821428,191479540,191757044]) (.leaf [191886069])) (.branch (.leaf [192127734,191288054,191483638]) (.leaf [192508663,193171191,192567031])))) (.branch (.branch (.branch (.leaf [192819960,193129208,191465208,191585016]) (.leaf [191364857])) (.branch (.leaf []) (.leaf [191424251,191546107]))) (.branch (.branch (.leaf [190364412,193736444]) (.leaf [194263805])) (.branch (.leaf []) (.leaf [190249727,190358271]))))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [191508224]) (.leaf [192586497])) (.branch (.leaf [192649986,191213314,193135362,191314690,191673090]) (.leaf [194158339,190295811]))) (.branch (.branch (.leaf [191516420,191483652,192207620,192946948,190238468]) (.leaf [192646917])) (.branch (.leaf [192656134]) (.leaf [192825095])))) (.branch (.branch (.branch (.leaf [193723144]) (.leaf [192275209])) (.branch (.leaf [193348362,191475466]) (.leaf [191664907,191739659]))) (.branch (.branch (.leaf [191682316,194056972,193536780,193645324]) (.leaf [191615757,194131725,192722701,191601421])) (.branch (.leaf [191188750,192057102]) (.leaf [194515727,191800079,191912719]))))) (.branch (.branch (.branch (.branch (.leaf []) (.leaf [191334161,192744209])) (.branch (.leaf [192026386,191528722]) (.leaf []))) (.branch (.branch (.leaf [192389908,192345876]) (.leaf [])) (.branch (.leaf [193732374,193878806,191486742]) (.leaf [190736151,193981207,192715543,191429399])))) (.branch (.branch (.branch (.leaf [191930136,193159960]) (.leaf [194243353])) (.branch (.leaf [194183962]) (.leaf [193179419,190463771,194475803,193399579,194038555]))) (.branch (.branch (.leaf [192486172]) (.leaf [190784285,191553309])) (.branch (.leaf [193388318,193747742,192195358,192807710,191495966]) (.leaf [191994655])))))) (.branch (.branch (.branch (.branch (.branch (.leaf [191861536,192313120,192660256]) (.leaf [191476513])) (.branch (.leaf [193658658,192158498]) (.leaf [191303459]))) (.branch (.branch (.leaf [192386852,191220516,194033444,192705316]) (.leaf [193888037,191163173,193794853])) (.branch (.leaf [194086694,193199910]) (.leaf [190826279,190803751])))) (.branch (.branch (.branch (.leaf [191369000,191212328,192863016,191149864]) (.leaf [191009577,192354089])) (.branch (.leaf [192601898]) (.leaf []))) (.branch (.branch (.leaf []) (.leaf [190699309,191750957])) (.branch (.leaf [194370350]) (.leaf [194262831,193277743,192045871]))))) (.branch (.branch (.branch (.branch (.leaf [193129264,191975216]) (.leaf [])) (.branch (.leaf [191705906]) (.leaf [192468787]))) (.branch (.branch (.leaf [194090804,191540020,191535924]) (.leaf [194436917,191478581])) (.branch (.leaf [190719798]) (.leaf [191018807,192041783,191826743])))) (.branch (.branch (.branch (.leaf [193969976]) (.leaf [193349433,193356601,191928121])) (.branch (.leaf [192017210,191421242,191508282]) (.leaf []))) (.branch (.branch (.leaf [194104124,192599868,191673148]) (.leaf [191153981])) (.branch (.leaf [191414078,193188670,190922558,191708990]) (.leaf [190708543,193590079,191132479,192184127]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [193267520,192819008,191775552]) (.leaf [192083777])) (.branch (.leaf [192814914,190344002]) (.leaf [194006851]))) (.branch (.branch (.leaf [194345796]) (.leaf [194099013,194022213])) (.branch (.leaf [194378566,192163654,192716614,193876806]) (.leaf [])))) (.branch (.branch (.branch (.leaf [191750984,191844168]) (.leaf [193749833])) (.branch (.leaf [194467658]) (.leaf [192187211]))) (.branch (.branch (.leaf [194419532]) (.leaf [192161613])) (.branch (.leaf [191705934,192024398]) (.leaf [194087759,193710927]))))) (.branch (.branch (.branch (.branch (.leaf [191344464]) (.leaf [191509329])) (.branch (.leaf [191641426]) (.leaf [191674195,192660307]))) (.branch (.branch (.leaf [192164692]) (.leaf [192413525,194237269,191534933,192480085])) (.branch (.leaf [192404310,192301910,193232726,191547222,193738582]) (.leaf [191489879])))) (.branch (.branch (.branch (.leaf [193397592,193205080,192066392,193794904]) (.leaf [193240921,190671705])) (.branch (.leaf [191193946]) (.leaf [194202459,191476571]))) (.branch (.branch (.leaf [194139996,191601500,191490908]) (.leaf [193994589])) (.leaf []))))) (.branch (.branch (.branch (.branch (.branch (.leaf [193199968]) (.leaf [192896865,191143777])) (.branch (.leaf []) (.leaf [191268707,190374755]))) (.branch (.branch (.leaf []) (.leaf [193292133])) (.branch (.leaf [191867750]) (.leaf [193121127])))) (.branch (.branch (.branch (.leaf [192963432]) (.leaf [193595241,190719849])) (.branch (.leaf [192205674]) (.leaf []))) (.branch (.branch (.leaf [190917484,191862636,192082796,193081196]) (.leaf [192233325])) (.branch (.leaf [194430830]) (.leaf [192630639]))))) (.branch (.branch (.branch (.branch (.leaf [193661808,192035696]) (.leaf [194386801,190970737,191994737])) (.branch (.leaf [191038322]) (.leaf [191929203,191584115]))) (.branch (.branch (.leaf [192191348,193817460]) (.leaf [])) (.branch (.leaf [191932278,194006902]) (.leaf [192245623,193329015,193201015])))) (.branch (.branch (.branch (.leaf [194360184]) (.leaf [])) (.branch (.leaf [190527354,191596410,192077690,193167226,190357370]) (.leaf [191182715,191844219]))) (.branch (.branch (.leaf [192496508,192980860,192266108]) (.leaf [194388861,193110909,193273725,191479677])) (.branch (.leaf [194257790,192563070]) (.leaf [192706431,192080767,190415743,192108415,192946047])))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [190785408]) (.leaf [191785857])) (.branch (.leaf [193067906]) (.leaf [193171331,191820675,192693123,193733507]))) (.branch (.branch (.leaf []) (.leaf [192857989,191310725])) (.branch (.leaf [192174982,190245766]) (.leaf [193644423])))) (.branch (.branch (.branch (.leaf [193014664,190940040,193827720]) (.leaf [191774601])) (.branch (.leaf [192594826,193992586,191609738,191911818]) (.leaf [193936267]))) (.branch (.branch (.leaf []) (.leaf [194021261,191842189,192660365])) (.branch (.leaf [193088398]) (.leaf [193031055]))))) (.branch (.branch (.branch (.branch (.leaf [191638416]) (.leaf [193235857,192053137])) (.branch (.leaf [192934802,191300498,193794962,191736722]) (.leaf [190628755,192001939,193532819]))) (.branch (.branch (.leaf [191597460,191944596]) (.leaf [191595413])) (.branch (.leaf [192888726]) (.leaf [193762199,191921047])))) (.branch (.branch (.branch (.leaf [193110936,193004440]) (.leaf [192684953,190752665,191525785])) (.branch (.leaf [193977242,193121178]) (.leaf [191566747,190289819,190917531]))) (.branch (.branch (.leaf [191938460,193062812,190400412,192786332,190368668]) (.leaf [192157597])) (.branch (.leaf [192033694,191598494,192711582]) (.leaf [192483231])))))) (.branch (.branch (.branch (.branch (.branch (.leaf []) (.leaf [193798049,192957345,192191393])) (.branch (.leaf []) (.leaf [190719907]))) (.branch (.branch (.leaf [192661412]) (.leaf [190331813,192804773])) (.branch (.leaf [192494502,194039718,190249894]) (.leaf [194029479])))) (.branch (.branch (.branch (.leaf [193576872,194204584,193884072]) (.leaf [192734121,193655721,193796009])) (.branch (.leaf []) (.leaf [192549803,191877035,192702379]))) (.branch (.branch (.leaf [194255788,191616940,191923116]) (.leaf [193974189,192490413,192041901,191559597])) (.branch (.leaf [192038830,194484142]) (.leaf [191591343]))))) (.branch (.branch (.branch (.branch (.leaf [194006960]) (.leaf [])) (.branch (.leaf [193618866]) (.leaf [193727411]))) (.branch (.branch (.leaf []) (.leaf [191844277])) (.branch (.leaf [191657910,193733558]) (.leaf [192532407,191213495])))) (.branch (.branch (.branch (.leaf [190622648]) (.leaf [191800249,191440825])) (.branch (.leaf [193755066,190720954,192465850]) (.leaf [191532987]))) (.branch (.branch (.leaf [190301116,191475644]) (.leaf [191143869,191325117])) (.branch (.leaf [191822782]) (.leaf [192168895]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf [191507392]) (.leaf [])) (.branch (.leaf [192668610]) (.leaf []))) (.branch (.branch (.leaf [190999492,191555524,194500548]) (.leaf [190463941,194466757,191736773])) (.branch (.leaf [191980486,190596038,192105414,191129542]) (.leaf [191370183,191174599,191771591,194008007,190238663])))) (.branch (.branch (.branch (.leaf [191322056]) (.leaf [191584201,190469065])) (.branch (.leaf [193153994,193710026]) (.leaf []))) (.branch (.branch (.leaf [191211468,193318860,191845324,191525836]) (.leaf [193136589,191640525])) (.branch (.leaf [191332302]) (.leaf []))))) (.branch (.branch (.branch (.branch (.leaf [192147408]) (.leaf [193568721,193737681])) (.branch (.leaf [192050130]) (.leaf [194416595]))) (.branch (.branch (.leaf [191909844,193121236]) (.leaf [192021461])) (.branch (.leaf []) (.leaf [191490007])))) (.branch (.branch (.branch (.leaf [192804824]) (.leaf [194498521,190823385])) (.branch (.leaf [191429594]) (.leaf [190931931,192512987]))) (.branch (.branch (.leaf []) (.leaf [192291805,191189981])) (.branch (.leaf [193412062,190356446,192702430]) (.leaf [191486943,192063455])))))) (.branch (.branch (.branch (.branch (.branch (.leaf []) (.leaf [191496161])) (.branch (.leaf [192579554]) (.leaf []))) (.branch (.branch (.leaf [193464292]) (.leaf [])) (.branch (.leaf [194110438,193766374]) (.leaf [194478055])))) (.branch (.branch (.branch (.leaf [193931240,191163368]) (.leaf [192246761,192377833])) (.branch (.leaf [190423018,190262250]) (.leaf [191665131,193122283]))) (.branch (.branch (.leaf [193721324]) (.leaf [190529517,192465901])) (.branch (.leaf [191533038]) (.leaf [191651823,191475695]))))) (.branch (.branch (.branch (.branch (.leaf [192369648,193482736,193733616]) (.leaf [191547377])) (.branch (.leaf [194529266,191739890,190438386]) (.leaf [192005107,193748979]))) (.branch (.branch (.leaf []) (.leaf [191769589])) (.branch (.leaf []) (.leaf [193710071,191934455,193027063,193549303])))) (.branch (.branch (.branch (.leaf [191613944,191478776]) (.leaf [192468985,191501305,191928313,192562169,191129593])) (.branch (.leaf [191581178]) (.leaf [192465915]))) (.branch (.branch (.leaf [192623612,191558652]) (.leaf [])) (.branch (.leaf [193216510,193029118,191723518]) (.leaf [191281151,193725439,191736831])))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def l : lowValues 190213751 194529437=L := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def t : makeTrie 10 L=T := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hit0 : List ℕ := eval% hitsAt T 190213751 194529437 0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def eq0 : hitsAt T 190213751 194529437 0=hit0 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hit1 : List ℕ := eval% hitsAt T 190213751 194529437 1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def eq1 : hitsAt T 190213751 194529437 1=hit1 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hit2 : List ℕ := eval% hitsAt T 190213751 194529437 2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def eq2 : hitsAt T 190213751 194529437 2=hit2 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hit3 : List ℕ := eval% hitsAt T 190213751 194529437 3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def eq3 : hitsAt T 190213751 194529437 3=hit3 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hit4 : List ℕ := eval% hitsAt T 190213751 194529437 4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def eq4 : hitsAt T 190213751 194529437 4=hit4 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hit5 : List ℕ := eval% hitsAt T 190213751 194529437 5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def eq5 : hitsAt T 190213751 194529437 5=hit5 := by decide +kernel

private def H : List ℕ := [hit0,hit1,hit2,hit3,hit4,hit5].flatten
private theorem hit_eq : hits T 190213751 194529437=H := by
  unfold hits H
  rw [List.flatMap_def,show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.map_cons,List.map_nil,eq0,eq1,eq2,eq3,eq4,eq5]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def lowTally : tally 12 L=1860 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def hitTally : tally 12 H=5 := by decide +kernel

set_option maxRecDepth 8000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  have numeric := page_result 190213751 194529437 1860 5 1855 L H T (by decide)
    l t hit_eq lowTally hitTally (by decide)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1
  refine (congrArg Finset.card ?_).trans numeric
  apply Finset.ext
  intro q
  simp only [mem_filter] <;> rfl

end Sparse148Arithmetic

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := Sparse148Arithmetic.answer
