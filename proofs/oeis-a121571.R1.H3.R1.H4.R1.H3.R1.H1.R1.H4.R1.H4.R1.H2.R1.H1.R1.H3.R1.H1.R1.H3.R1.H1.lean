import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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

def clipped : List ℕ → ℕ → ℕ → ℕ → List ℕ
  | _, 0, lo, hi => if lo=0 ∧ 0<hi then [0] else []
  | [], _+1, _, _ => []
  | w::ws, k+1, lo, hi =>
    clipped ws (k+1) lo hi ++
      (if w<hi then (clipped ws k (lo-w) (hi-w)).map (·+w) else [])

theorem clipped_iff (ws : List ℕ) (k lo hi q : ℕ) :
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


def v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240

theorem sums_eq (indices : List ℕ) (w : ℕ → ℕ) (k : ℕ) :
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

end Sparse148Arithmetic
namespace QueryBounds
open Sparse148Arithmetic

abbrev Plan := List (ℕ × List ℕ)

def floor : Plan → ℕ → ℕ
  | [], 0 => 0
  | [], _+1 => 1000000000
  | (_,bs)::_, k => bs[k]?.getD 0

def valid : Plan → Bool
  | [] => true
  | (w,bs)::rest =>
    let p := (w,bs)::rest
    decide (floor p 0=0) && ((List.range 7).all fun i =>
      decide (floor p (i+1) ≤ floor rest (i+1) ∧ floor p (i+1) ≤ floor rest i + w)) &&
      valid rest

def bound (p : Plan) (check : valid p = true) (k : ℕ) (hk : k ≤ 7)
    (x : ℕ) (hx : x ∈ sums (p.map Prod.fst) k) : floor p k ≤ x := by
  induction p generalizing k x with
  | nil =>
    cases k with
    | zero => simp [floor]
    | succ k => simp [sums] at hx
  | cons row rest ih =>
    obtain ⟨w,bs⟩ := row
    simp only [valid,Bool.and_eq_true_iff,decide_eq_true_eq] at check
    cases k with
    | zero => rw [check.1.1]; omega
    | succ k =>
      have limits := of_decide_eq_true (List.all_eq_true.mp check.1.2 k (List.mem_range.mpr (by omega)))
      simp only [List.map_cons,sums,List.mem_append,List.mem_map] at hx
      rcases hx with present|⟨v,previous,rfl⟩
      · exact Nat.le_trans limits.1 (ih check.2 _ hk _ present)
      · exact Nat.le_trans limits.2 (Nat.add_le_add_right (ih check.2 _ (by omega) _ previous) _)

def values : Plan → ℕ → ℕ → List ℕ
  | _, 0, _ => [0]
  | [], _+1, _ => []
  | (w,bs)::rest,k+1,cap =>
    if cap < floor ((w,bs)::rest) (k+1) then [] else
      values rest (k+1) cap ++
        (if w ≤ cap then (values rest k (cap-w)).map (· + w) else [])

theorem covers (p : Plan) (check : valid p=true) (k : ℕ) (hk : k≤7)
    (cap x : ℕ) (inside : x≤cap) (hx : x∈sums (p.map Prod.fst) k) :
    x ∈ values p k cap := by
  induction p generalizing k cap x with
  | nil => cases k <;> simpa [sums,values] using hx
  | cons row rest ih =>
    obtain ⟨w,bs⟩ := row
    have tail := (Bool.and_eq_true_iff.mp check).2
    cases k with
    | zero => simpa [sums,values] using hx
    | succ k =>
      have low := bound _ check _ hk _ hx
      rw [values,if_neg (by omega)]
      simp only [List.map_cons,sums,List.mem_append,List.mem_map] at hx
      apply List.mem_append.mpr
      rcases hx with present|⟨v,previous,rfl⟩
      · exact Or.inl (ih tail _ hk _ _ inside present)
      · right
        rw [if_pos (by omega)]
        exact List.mem_map.mpr ⟨v,ih tail _ (by omega) _ _ (by omega) previous,rfl⟩
end QueryBounds

namespace AbsenceRows

def lookup (table : List ℕ) (k : ℕ) := table[k]?.getD 0

def trim (v cap : ℕ) := if v >>> (cap + 1) = 0 then v else v % (1 <<< (cap + 1))

theorem trim_bit (v cap q : ℕ) (inside : q≤cap) : (trim v cap).testBit q=v.testBit q := by
  unfold trim
  split
  · rfl
  · simp [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,show q<cap+1 by omega]

def cell (cap w : ℕ) (state : List ℕ) : ℕ → ℕ
  | 0 => lookup state 0
  | k+1 => if w≤cap then lookup state (k+1) ||| (trim (lookup state k) (cap-w) <<< w)
          else lookup state (k+1)

def advance (rank cap w : ℕ) (state : List ℕ) : List ℕ :=
  (List.range (rank+1)).map (cell cap w state)

def run (rank cap : ℕ) (state : List ℕ) (ws : List ℕ) : List ℕ :=
  ws.foldl (fun table w => advance rank cap w table) state

def Exact (rank cap : ℕ) (state ws : List ℕ) : Prop :=
  ∀ k≤rank, ∀ q≤cap, (lookup state k).testBit q=true ↔ q∈Sparse148Arithmetic.sums ws k

theorem base (rank cap : ℕ) : Exact rank cap [1] [] := by
  intro k _ q _
  cases k <;> simp [lookup,Sparse148Arithmetic.sums,Nat.testBit_one_eq_true_iff_self_eq_zero]

private theorem sums_zero (ws : List ℕ) : Sparse148Arithmetic.sums ws 0 = [0] := by
  cases ws <;> rfl

theorem step (rank cap w : ℕ) (state ws : List ℕ) (h : Exact rank cap state ws) :
    Exact rank cap (advance rank cap w state) (w::ws) := by
  intro k hk q hq
  have here : lookup (advance rank cap w state) k = cell cap w state k := by
    simp [lookup,advance,List.getElem?_range (show k<rank+1 by omega)]
  rw [here]
  cases k with
  | zero =>
    simpa only [cell,sums_zero] using h 0 hk q hq
  | succ k =>
    have smaller : k≤rank := by omega
    by_cases reach : w≤q
    · have good : w≤cap := reach.trans hq
      have index : q-w≤cap-w := Nat.sub_le_sub_right hq _
      rw [cell,if_pos good,Nat.testBit_lor,Nat.testBit_shiftLeft,trim_bit _ _ _ index]
      simp only [decide_eq_true reach,Bool.true_and,Bool.or_eq_true,
        h (k+1) hk q hq,h k smaller (q-w) (by omega : q-w≤cap),
        Sparse148Arithmetic.sums,List.mem_append,List.mem_map]
      refine or_congr Iff.rfl ?_
      constructor
      · intro yes
        exact ⟨q-w,yes,by omega⟩
      · rintro ⟨t,mem,eq⟩
        rwa [show q-w=t by omega]
    · have right_empty : ¬ ∃ t∈Sparse148Arithmetic.sums ws k, t+w=q := by
        rintro ⟨t,_,eq⟩
        omega
      by_cases okay : w≤cap
      · simp only [cell,if_pos okay,Nat.testBit_lor,Nat.testBit_shiftLeft,decide_eq_false reach,
          Bool.false_and,Bool.or_false,h (k+1) hk q hq,Sparse148Arithmetic.sums,List.mem_append,
          List.mem_map,right_empty,or_false]
      · simp only [cell,if_neg okay,h (k+1) hk q hq,Sparse148Arithmetic.sums,List.mem_append,
          List.mem_map,right_empty,or_false]

theorem run_exact (rank cap : ℕ) (state ws more : List ℕ) (h : Exact rank cap state ws) :
    Exact rank cap (run rank cap state more) (more.reverse ++ ws) := by
  induction more generalizing state ws with
  | nil => exact h
  | cons w more ih =>
    simpa only [run,List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using
      ih (advance rank cap w state) (w::ws) (step rank cap w state ws h)

end AbsenceRows

namespace RankMinimum
open Finset Sparse148Arithmetic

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



private theorem minimumList (xs : List ℕ) (nodup : xs.Nodup) (f : ℕ → ℕ)
    (c k val : ℕ) (A : Finset ℕ)
    (asc : ∀ i ∈ A, f i ≤ c) (high : ∀ i ∈ xs.toFinset \ A, c≤f i)
    (ac : A.card=k) (total : ∑ i ∈ A, f i = val)
    (s : List ℕ) (h : s∈xs.sublistsLen k) :
    val ≤ (s.map f).sum := by
  obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp h
  have sd := List.Sublist.nodup sub nodup
  have sc : s.toFinset.card=k := (List.toFinset_card_of_nodup sd).trans len
  have bound := minimum_sum A s.toFinset f c asc
    (fun i hi => high i (Finset.mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp (Finset.mem_sdiff.mp hi).1)),
        (Finset.mem_sdiff.mp hi).2⟩)) (by rw [ac,sc])
  rw [total,List.sum_toFinset f sd] at bound
  exact bound

def costDown (i : ℕ) : ℕ := v 50-v i
def costUp (i : ℕ) : ℕ := v i-v 50

private def cheapD : Finset ℕ := (List.range' 45 6).toFinset
private def cheapU : Finset ℕ := (List.range' 51 6).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 6) :
    20236779 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 5474534 6 20236779 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 26).sublistsLen 6) :
    33683078 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 26) List.nodup_range' costUp 9440473 6 33683078 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum
namespace RankAbsence
open Sparse148Arithmetic
private abbrev cap : ℕ := 77161901
private abbrev rank : ℕ := 6
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([232169023,232174938,232187518,232189910,232214816,232225287,232272945,232275926,232317081,232320338,232341901,232343691,232344484,232359677,232415714,232435689,232436937,232437275,232438093,232439874,232448701,232457194,232457259,232469804,232491814,232507937,232520890,232542809,232570302,232591727,232591909,232602706,232624560,232634670,232651600,232653608,232693723,232696678,232712463,232811066,232812286,232831841,232840261,232891428,232924079,232924218,232942133,232944537,232945438,232953364,232962854,232983408,232997886,233000636,233007883,233022061,233027673,233056972,233091226,233150649,233153175,233163722,233164537,233182373,233191203,233203016,233247322,233257335,233273838,233311746,233340423,233391062,233400981,233402941,233410207,233436728,233459039,233487207,233494218,233508280,233509124,233520325,233520681,233520863,233554297,233608140,233634461,233663824,233810010,233821220] : List ℕ)

private def qp : P.all (fun q => decide (156659319≤q ∧ q≤156659319+cap))=true :=
  by decide +kernel

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap :=
  of_decide_eq_true (List.all_eq_true.mp qp q inside)

private abbrev rowCap : ℕ := 43478823

private def pack0 : Array ℕ := #[0x2d825844aa29447,0x1e9932f6533ca26943c,0x1469,0x1673,0x22672e765b2096392b2,0x17972ec65898a9212b7,0x15e5,0x0,0x0,0x198132d85894a07132d,0x15d0,0x0,0x5990adb9558,0x24e02f365da4baa140d,0xcf393b8,0x8551044956a,0x51309cf9340,0xab0928c,0x6158be79789,0x3e7876b0e891c2f,0x174f,0x6f2cbd31349,0x10b61341,0xec19b9435f4685c9f512ee,0x3e4a7900e191537,0x3eea66ccc95158e,0x1bc533e2623cc3b9723,0x36d65b44a9d1386,0xe1419a8,0xeae9690,0x19ad,0x14b9,0x6e60bc81576,0xcab9478,0x3a9e59bca8894cb,0x1730,0x6600a4913c9,0x80288fd11e5,0x473c6034a809457,0x319e5460a839346,0x13ae,0x77c8e1b94fa,0x430c612c9749260,0x1a4232105adca5593b2,0x5df0b5a947a,0x77c4d0f933f,0x2dde58cca9d132f,0xa0b8b781293,0x5764a4e93e7,0x6f64a6f942f,0x1322,0x2616,0x0,0x17ee,0x0,0x1ef5,0x5f14a641221,0x5becb171386,0x1e15,0xc30182c,0x388e6df0ad69415,0x1a7033346110a0b1394,0x1abf,0x6468b8d9244]

private def pack1 : Array ℕ := #[0x1a2f,0x796cb161451,0x0,0x14ce,0xa26cb7d14fa,0x461c710cbdd9499,0x9d4cf1d95f5,0xe9d9ac1,0xd5b12e2,0x1802,0x73b4e119479,0xa384d919287,0x6358c4f17f3,0x15fc,0x1740,0x13649692,0x13c4,0x0,0x161f,0x50d260fcbc4947a,0x1a87,0xfac1820,0xea1945f,0x3bde6864b781627,0x9c49316,0x6934bae1608,0x0,0x1a5b,0x670caf815c0,0x27e6,0x220e,0xbe1935a,0xb0c93a8,0x12e71fbd,0xcaf97fb,0x238c,0x1401,0x0,0x0,0x0,0x7f44ac9136e,0x47926d14acb1283,0x1db8,0x6548b281353,0xedc937a,0x10d8992d,0x12401b81,0x0,0x6dd0c7312ef,0x5844b061546,0x82f0d161969,0x0,0x6570c0696ce,0xcd493f9,0xf521814,0x0,0x894cafa94ee,0x5e44b4b959a,0x18b1,0x0,0xb8292d6,0xcc11382,0x1ada34825a64b4a1328,0xda113e5]

private def pack2 : Array ℕ := #[0x14ed,0x1247926e,0x1ea62d48575ca3e133d,0xc951662,0x1272184a,0x89dd09c9311,0xfca1c8e2fda5b849e713bf,0x0,0x17f6,0x1f21,0x3af85754a7594c9,0x104796e4,0x8af50a71563,0x159c,0xc9a97cd,0x159a,0x17082bb85128a03134b,0x229d2fea5424a6a1222,0xc8095b5,0xbee9369,0x7760e3b192c,0x196e,0xb749641,0x5714abf13ef,0x6a0cd2f1348,0x5d58a451409,0xb591429,0x58849ec12b3,0x17e8,0x8f911de9a2d,0x91a4eb5134e,0xdc21409,0x7208e0d95d0,0x869504b9ecb,0x894506a9b5230a260349c7135a,0xbf59778,0x0,0xe599509,0x7af4ba61639,0x1b9d,0x176c,0xfec9f04,0x0,0x1602,0x2875,0x3b8273b0b521542,0x137e,0xc6d931d,0xc1b97e2,0x90c8c191550,0x2790,0x13cc,0x12fd,0x110d161a,0x1583,0x2429,0x1bc0,0x623c9a192d0,0x74b0b52136b,0x1c37,0x69cccd412ce,0x7fa0c529677,0x0,0xe37944e]

private def pack3 : Array ℕ := #[0x0,0x168d,0x13a3,0x185a,0x7244b879651,0x10aa1852,0xa849444,0x6d9cb2112d1,0x323460dca1c938e,0x1f3c,0xbe992f1,0x2493,0x662cb81161f,0x1b3c349060e8bcf947e,0xadd952a,0x5f34bd9147f,0x48e688a8bb99723,0x60c0b6595e8,0xeaf12c9,0xb0f95b5,0x3f047058aa714bb,0x17a0,0xda312f2,0x4358655cbbb1407,0x1fc13cee6d38cff157e,0xac414c2,0xbba12ca,0x48a47e98aaf14a4,0x38be64d8a6b94b5,0x19a0,0x1c3f34d260fcbe59551,0x88e907e9d8e,0xa5592bf,0x74b0a799384,0x18512c4e5534a9c1372,0x3dca5ea8a0f12f7,0x829cc359547,0x1b14,0x60e899a9320,0x2ea85ce8af815b3,0xf479204,0x29bc5324a2592c1,0x16cc,0x82b4bfd139b,0x232d,0x1dc62fe05ef096312b1,0x1544,0x343a59d8af11370,0x2c0251a0a1a12c5,0x3d826eb8bc2150d,0xad1132c,0x16be,0x8d991501323,0x10089574,0xa114b5893e7,0xf58981f,0x0,0x1251987a2bb24d7099d9302,0x8134a4c93c3,0x50988d6ce4c94ee,0xa8293ba,0x16be,0x16ea,0x0]

private def pack4 : Array ℕ := #[0x62389769284,0x8e98b4914a6,0x5418a6b94d2,0x329050a0a099348,0x1676,0x431c51e898e930f,0x0,0x2e605ca090811fb,0x91c4e83948e,0x15e0,0x6d80cbc98b0,0x1f063b12652ca899510,0x67dc97c1276,0x4f209b61257,0x5d84b2c1655,0xdb8938d,0x0,0x630cbf013a4,0x1440,0x0,0x0,0xb5595c8,0xb7b144f,0x28a43cd64f189bc1337,0x5dd8a1b938d,0xca19721,0xa6f1237,0x4d18714cde414a9,0x155e,0xa1e0b959378,0x28263fa26144ba69749,0x7dc0ce019b0,0xaad1407,0xbaa12db,0x13071db9363c58e4a9a9531,0x8b64bc4971d,0x1f50,0xeaf1a10,0x1906,0x6c94bf41571,0x0,0x0,0x0,0x4a066434ae81253,0xcc9162b,0x165d,0x1dce,0x0,0xb719413,0x5aa0a339445,0x1e603bda6ed8aa313f4,0x9cb929e1935,0x6500c9598a9,0x0,0x825ce241bd533d45278a15932e,0x71ecd5712ac,0x1691,0x19a6,0x216f3cfe74e0c2517d2,0xa468d319896,0x0,0x168e,0x1b20,0x138112d7]

private def pack5 : Array ℕ := #[0xe2999b5,0x10211896,0x1695,0x0,0xd1d979d,0x167e,0x4ff49ad9339,0x1967303854249d212c1,0x0,0xdc01b51350c6780c3f12d1,0x15a8,0x12f1,0x0,0x32d064e4bd49666,0x55d495c1257,0x1726,0x177f,0xac8945c,0xfe29b8a32446440b17935d,0x81c4cb91327,0x1a4231a25e309b5922a,0x1506,0x76b4e4f954e,0x7964bad160d,0x16b9,0xa7c92ee,0x181a,0x1354,0xf0a174c,0x537c9ba12c9,0xacf1456,0x1a07,0x405e766cdfe1452,0x123e9b58,0x1257a2cd,0xbf79247,0x6e0cb6095ed,0x287e4fa89d012bd,0x203a,0x11cc17ee,0x1955,0x0,0x1e22,0x15d6,0x47b05cf4b289253,0xf2017c8,0x183e,0x193431d45c08a2811eb,0x438061f8c1f9439,0x1c2831e456c0a69947e,0x787c9971226,0x3dc0618ca751238,0x1812,0x66a8cca961d,0x1c072c8857ecabc945d,0xe64164b2a3c50a49cb136b,0x595ca7414bc,0xa029317,0x342055dca1613e3,0x6160b0112c5,0x1e65,0x8b091279637,0x0,0x1fff3fc0742cb2013ea]

private def pack6 : Array ℕ := #[0x7134c1c14a3,0x13f49738,0xc599744,0x0,0x1d082c404ee89a39331,0x9744a90132d,0x22ae,0x40326fe8b2315d3,0x6bc0ce894a7,0x743cdc5177e,0x0,0xa1713bb,0x0,0x1af7,0x36f86878c9d946f,0xcaa9438,0x102d1740,0x17ec,0x609cc031723,0x285d,0x1e42,0x6344a2c1373,0xed2960f,0x0,0xe0596cf,0x16b9,0x0,0x66e8c521442,0x62f8a4c935c,0xb171314,0x0,0x168c,0x65a099112af,0x12519416,0xce713c4,0xee317c3,0x6d64ca197b5,0x7060aab93d6,0xbdb1614,0x89d8dd713ff,0xca0972b,0x418e68009c1133f,0x7064a0913fc,0x9134e9d9c70,0x3b406ae4c6994e8,0x15a5,0x1482,0x7154d919386,0x27f948a87724c5092d0,0x57e8a77138d,0x1c50,0x14e4,0xdd89407,0x13e2,0x1fae3f186238bb8956c,0xc1692cc,0x8a88aa814d7,0x10cc96d2,0x3b2c6d90b3b1559,0xf4612d7,0x9261212a024401e6034ae21338,0x8a04a7e94ba,0x8d08b6c9247,0x71d0d9b14b8]

private def pack7 : Array ℕ := #[0x3c1877dcd3f9991,0x10451bf1,0x5f34b1314c1,0xc8f1546,0x1779,0xf3919d9,0x72e8a19140e,0x116396052be65778a779340,0x5b189991308,0x1e47,0x96b121a,0x3934525c9f692d7,0xb2c94ae,0x1494132b,0x32a85f54aa59329,0x812cbd49793,0xbe81441,0x1388164b,0x2480304e5cf0a401333,0xa1e0f199e12,0x15b8,0x1433,0xf489ab2,0x76e8a23942a,0x7998b639325,0x1581,0x445071e4cb3189a2d4c5868b0c14cf,0x37446a50c641302,0x7138d69120a,0x241f,0x131c,0x113216b0,0x18ba2e0a5c00b1d12e1,0x440e6748acd13a2,0x1271,0xceb1901,0x14ed,0xc1e92eb,0x12261304,0x3a5c5ef8b7a96e9,0x2336,0x0,0xc411327,0x78bcc9715f2,0x31064c7498c1252,0x2821,0x166a,0x382e5c58b0813da,0xc1c166b,0xd9f94c8,0x27cb,0x241a,0xc059729,0x3f0061d0b1a15bd,0x15bb,0x247844046528b211411,0x1a07,0x13a5,0x13a3,0x11159db2,0x2457,0x2518,0x31ee5e20b4715de,0xda8924f]

private def pack8 : Array ℕ := #[0x2813,0x0,0xb6f9570,0x70f8c9c9300,0x97ecdbb9b34,0xad79387,0x249d,0xd131539,0xcaf933c,0x6ceca6c9397,0x6f009b5924e,0x12e8,0xbad9501,0xa7012c1,0x66a0cbf9613,0xcc11673,0x12609f753e0459e8aa192e9,0x1354,0x66f8c3a13fb,0x5da8b099492,0x11549462,0xf2799a3,0x165c,0x6274b0593fb,0x0,0x386e6be8bc59779,0x124616c1,0xb9493f3,0x0,0x6388ab0955d,0x89d0d52128b,0xc6b1511,0x20cb,0xa2891799fe03cf67660e901345,0x6230a1893d4,0x14db,0x0,0x4d147720d841486,0xa378e951509,0x1cb4,0x8130e971917,0x141a,0x26c6,0x1b67353862f8b3b94ee,0x78d0b7f953e,0x13dc,0x4750758ce8097e6,0xd07145f,0x404a5a78ad79326,0x8390aaa921c,0x10c8147f,0x6330b0d94cf,0x6928b351397,0x60b09d8133d,0x0,0x3b405dfcb5a12b7,0xcda13cf,0x7f2cd389614,0x12009f29,0x1da3,0x1802,0x71f8c2c97b4,0x72f09c3135f,0xdc5940b]

private def pack9 : Array ℕ := #[0x1582,0x1a1d,0x90b0d521873,0x5e10b131543,0xaae9353,0xc819348,0x110a13f4,0x5cc4a07132b,0x2465,0x0,0x5534a6c94be,0x7d54cd69519,0x13c9,0x605ca0c92d7,0x30d66124b3392c1,0x125a,0xf9a14ac,0xffa9e4230d05318a279201,0xb2993d4,0x40205cc8b171314,0x1294,0x38545940a401476,0x16ea,0xaf51416,0xce713cb,0x32da5d84aa593bd,0x3ef46c30c1014d2,0x0,0x17b6,0x39ac5524a829333,0x1e08329a63d0b041469,0xbad9441,0x12649878,0xe9d99a8,0x3efc6fc0d369446,0x0,0x0,0x12009b23,0x0,0x207a,0x127aa412,0xb2e15e9,0x0,0x4f689cc930d,0x116ea1fa40b46174bf51435,0x6e0caeb9256,0x0,0x23a8,0x36d26a50b2295d2,0x65aca0a93bf,0x5920ac094ed,0x8640b43135d,0x30f85cd4ac31247,0x237b,0x1369,0x146e,0x151d,0x10b19af9,0x1650,0x7390acd1517,0x13f4,0xc709212,0x4834693cc989438,0x80b8d661382]

private def pack10 : Array ℕ := #[0x10759c8e,0x0,0x8808a959434,0xf0b13dd,0x3da669d89d892ec,0x1685,0x1313,0x9f09308,0x9200d0d13b4,0xa369309,0x15fd,0x16ba,0x6708b0b130d,0xd37183d,0x1ede,0x14a2,0x40865ea8b4e13fe,0x6fe0c2b1402,0x2027,0x1610,0x0,0x1461,0xf079c3431a86044be01705,0x17e7,0x6b24adb14d3,0x155d,0x5af0afc94ed,0x9be920e,0x8a90e65193631625fb8b6d9475,0x1345,0x0,0x1469,0x68dca77125d,0xda615ba,0x90a4eef9348,0x1ad7,0x607cb1e12d6,0x54cca20143c,0x1dd52e8e58a0ae09560,0x11e9983d,0x101118322f7e4ef89d4923b,0x44d4586c99892e7,0x1bbd2db851f0a081348,0x1625,0x7828c0e13b4,0x31ba52a8a1213c7,0xc5014db,0x9d39392,0x66e8b571604,0x16c5,0x1987,0xb3095ee,0x3f4c5258a06935d,0x1658,0xc31176f,0x72fce2613d6,0x1846,0x1cc233ba6274bbf9440,0x5928a1c1330,0x13e5,0x58b8ad112b0,0x6aa8b429567,0x35d06068b829220,0x666cbe41304]

private def pack11 : Array ℕ := #[0x138a,0xd0b15f7,0x6e44a7693ce,0x170c2b60561ca9993cf,0x626cc46158a,0x83249ce92b4,0x3be874a4cbc95c2,0x83a8a7a131b,0x2ce857b4abc9372,0x1eb1,0x27484e666f70d2b9432,0x15fe,0xa5292ca,0xcc69896,0x183f,0x4f5c848d04a174e,0x17a2,0x1ee8,0x17e6,0x1e7c,0xb6814de,0xe681526,0xd4199a0,0x1a78,0x0,0x0,0x0,0x247a,0xc5e1864,0x9dbcc9b147d,0x14a3,0x12f9,0x5e40b5213ea,0x1c7336ce6508a549265,0x0,0x3f606424c0913ee,0x1616,0x1c2d2f2e5ce0b3692a6,0x3fb073b0bce92d0,0xecc15c5,0x9100bf894d4,0x48b262c8b291520,0x8544be3140e,0x32a06434ac512f1,0x6eb4cd412bc,0x2241,0x7ce4ad7156f,0x0,0x33566654cc49329,0x0,0xe4f9886306e546c9de1357,0x1363,0x1793,0xb901500,0xd109a0c,0x101a1c7e,0xe9f9343,0x12e8,0xc0497f4,0x3c386c40d4395ee,0x0,0x0,0x2096,0x61bcc1493d6]

private def pack12 : Array ℕ := #[0x1aba,0xe6217ef,0x0,0xc221451,0x148a,0xfe295d7,0x2015,0x17c3,0x1771,0x1a48,0x1dfd,0x141b,0x5564a329224,0x11d19c3c3060603cb46937a,0xcfb9995,0xb8a144a,0x188e,0x112b218b34485790ac8957c,0xe3c1343,0x62b4a7e1232,0x59d89f31363,0x223c,0x8becd3015f7,0xf0e1b86,0x1ae2,0x151a,0x0,0x7010aed13cf,0x234a,0x83f500d1679,0x14cf,0x13c2,0x0,0x7b94f01172b,0x178b,0x0,0x7ec0fca95b8,0x30ca5dc4a301365,0x5e6cb671573,0x0,0x1d98,0xe98964d,0x7e0cc7214b6,0xc26153c,0xcdd190b,0x1e17,0x3ad65c04b66140e,0xfab997d,0x0,0xdff959a,0xa9c94e9,0x2022,0x5ffc9ef12b6,0x385061c0bd79382,0x2770,0x7828a8c92d0,0x152b,0x1b9532ec624ca6513e5,0x0,0x178b,0xf8e9313,0x8228cbe9464,0x2ba452a898a1252,0x9e993aa]

private def pack13 : Array ℕ := #[0x32c4637cc149408,0x0,0x1445,0x0,0x16c7,0xef21c4b,0xc0017fc,0x2195,0x0,0x1660,0x1ebe32e463fca7f14e9,0x60f0a6e13c8,0x1863,0xb689448,0x40ba729897312d1,0x33fe626cab212c4,0x121615f1,0x5e6ca5c92e3,0x6a54a3a9358,0x50509e9934c,0xf4493d9,0x103892cc,0x61f4991925d,0xe7499e7,0x103fa00c38e2702cdfb13f4,0x1e59,0x0,0x12901cf033ba61e0bca971d2adc5044a061346,0x28b63e1667cccef124e,0xa5d4e3899862f4a5494a1d13c7,0x1dc3,0x8570be29505,0x4d3c73ccb201549,0x4eba6964bb7130d,0x37566924b959401,0x1f44,0x0,0x158e,0xc18963a,0xca8958f,0xed296fe,0x1376,0x34445caca9d9422,0x7b64e191ae12e725cd09e41377,0x371a6b68a8f9485,0x15cb,0xc651323,0x39826868a8e1517,0x47566308983926d,0x5e749d992c7,0xb5913b1,0x101a146e,0x864cc93181a,0x225a,0x0,0x3c385e64b3d9256,0x16b9,0x580ca4a1342,0x0,0x64c4c369581,0xf1494a1,0x2f5056e49f5927c,0x3294580caf693c1,0x46a08cecc201655]

private def pack14 : Array ℕ := #[0x7044da21594,0x19cc,0x10199732,0x198d,0x476c64b0c23937c,0x36486548c6613aa,0x1469,0xa8a93ee,0x163e,0xc8616b4,0x64c49bf9251,0x33e461a8c1f92fd,0x245e,0x9d48aea95c0,0x140797c3,0xc789627,0x2246,0x9de93a8,0x4bee8ddcb1d95a9,0x817cbb696d9,0xcbb93bc,0xb021398,0x81e4a11939d,0x0,0x407c6014acb141a,0x107f953a,0x1e612e885788a6f139f,0x37c0694cb9c13a5,0xcbd95ed,0xaa013f9,0x236340c252e899912c6,0x1520,0xafe146c,0x2f6a5920ab99215,0x10a5a0843de47924f0799c0,0x1623,0xf8493e4,0x159d,0x39b46fdcc3997a8,0x8db4a1f940b,0x0,0x11129da5,0xada1566,0x0,0x0,0x1b8d,0x139c,0xffe9d78,0x0,0xb789463,0x0,0x6d80ad49484,0x0,0xcdd18d72dc253649c51360,0x119d9526,0x6604c399391,0x785cd16944c,0x34565e88b5f94c9,0x1bcd35d06368b45930e,0x596ca5e942e,0x146a1bff30da5ca4a8f93cb,0xc0997c3,0xc681473,0x1211]

private def pack15 : Array ℕ := #[0x9af0b5f9655,0x0,0x3f566110c201417,0x0,0x1ee5386667dca7f14a7,0x2061,0x764cb161628,0x6200c0a136a,0x10231ccd3436636ca9192e6,0x55dcaaa9373,0x7800d2013cd,0x21ef33ec637cb3415f5,0x3c5c7030d121285,0xe65935f,0x6fa0a1f1424,0xb63934a,0x301858c4a8414e6,0xa0993f6,0x1281,0x1615,0x2fb4566c9ad12f0,0x1658,0x3fd07284a759333,0x176c,0xd1b9a22,0xdce939b,0x0,0x13a3,0x6af4bee1716,0x6a74a6a1365,0x7d84c9c9824,0x0,0xdda1454,0xbff9513,0x1a1f,0x719c9e71318,0x66709b412f5,0x0,0x12a19807,0x0,0x47f66fb4c47929d,0x0,0x21dc2ebc5148a1813b7,0x11bc1a5e,0xcea9677,0x1354,0x19a32f3a55189c9123a,0x0,0x0,0x0,0xac293af,0x0,0x12c7,0x12889a16,0x0,0x0,0xa1d4fd319eb,0x6a5cafe9398,0xcf6140c,0x0,0x20b0,0xaf813e5,0x6d94a111298,0x1ac6]

private def pack16 : Array ℕ := #[0x5fc4bf61726,0xaeb146b,0x1695,0xe3298ae,0xaec93d7,0x0,0x0,0x169d,0xb721549,0x43586a44a4b93b4,0x0,0x207131ca5fb4a429350,0x8040d3018f1,0xc3c9508,0x7ad4ae2931c,0x23473cb25b34aea94da,0x305252009ce934a,0x3fe0769ca0892f0,0x50d27274a7993ad,0xf5e12b4,0x139c9611,0x2262,0x9944b20131d,0x39486d80a7d1333,0xe9492f3,0x16cb,0x0,0x382a65a8ca4133f,0xe691858,0x66b4a599306,0x0,0xcfe97bc2c5457989de1348,0x35746754b74923f,0xbca96e2,0x0,0x21373cac54f8a6593ce,0xda71327,0x3f6653289f4130a,0x13a5,0xf8f9c3e,0x1936,0xecd9424,0xa67945c,0x13ba,0xe151377,0x0,0xb83136d,0x0,0x1364,0x142b1a31,0x4ec09d39284,0x89d0aa9152f,0xce715a9,0x263e3dd07874c0c974c,0xd40191e,0x133a,0x5ed89c892c2,0x1cd02fe854d0a931226,0x40405cb0b8314d4,0x153a,0xf6c17c6,0x0,0x545095e123b,0x40ca6708b5f1322]

private def pack17 : Array ℕ := #[0x8444d091472,0x40cc60b0a0592ce,0x235a,0x120b9e4d,0x1ef934be5fe8a0c93a6,0x1e4e,0x130a,0xed018ba,0xe2813f4,0x7fb8e879884,0x1634,0x1d9e38a66e20b7014f6,0x1a38,0x6bdca7912aa,0x251d,0x6e189ee134c,0x141315df,0xb4e1583,0x537ca20135d,0x106d1f6b,0x4c1c90e0a4193c7,0x1484,0xea39b54,0x1ec23aa66be8d0b95c8,0x2421,0x8c5c979926c,0xc9e1868,0x31c45ffcac113b0,0x44126750c39934c,0x18df,0x118f19ad33245aa4b28151e,0x47464f3896512c6,0x0,0x15f4,0xbca92d1,0x279543165cb8b4d94fd,0x6600adf1306,0x14af,0x13b7,0xc5c9483,0x5da0b511365,0x1954,0x148e,0x2dd45b54b50954f,0x1040148a,0xa200d0f9543,0x13cd,0x17e4,0x1750,0x6d24d6b1807,0x13cb,0x9b99290,0x105c94d4,0x1931317c52f4a541426,0xc8d181c,0x2061,0x162b,0x0,0x28ee38d26ea4a919226,0xe7617c6,0x492e5070a099377,0x20fa,0x9b58cc89711,0x5f84b2413f9]

private def pack18 : Array ℕ := #[0x8d2913f91f9,0x4eb07b88c0a137e,0x6efcc699413,0x0,0x101393d8,0x1499,0xe9c199c,0x0,0xd2d19482d925390a711399,0x4ff09f11298,0x6c80b6713fb,0x0,0xb981374,0x1984,0x52d8a0f1326,0xd371464,0x0,0x2ed85b989f2131e,0xb0415f3,0x6da4c2b1707,0x14ef,0xbde15bf,0x22003210501c9f813db,0x166e,0x93b4be012d7,0xdac95a4,0x16f0,0x6bf4d209456,0xd7f15a8,0x24f432825fd4a4b93d6,0x0,0x18e5,0x1584,0x37585774a53927f,0x7fe8dfe16d5,0x813901613aa,0x9e749b61358,0x6358b1795f0,0x19e4,0x1e36,0x3e2a71b8a1c136b,0x5af8a0b93d8,0x89e0ed415de,0x1ecd,0x36526958ac09558,0x91f4dd71a31,0x6e40b0e9345,0xe5a950b,0xc889369,0xd841819,0x1bc9,0x176d,0x2d925a4cb3f13e0,0x63c09fa132e,0x19b1,0x1589,0x0,0xb7c9260,0x0,0x369c5c08af593c9,0x13d5,0x1870,0x0,0x4a4064d8a7513d3]

private def pack19 : Array ℕ := #[0xdbe1888,0x38305960a2613b5,0x8d98abe1382,0x2178,0x0,0x0,0x10a71e5b37f066bca659364,0x3c566818b5d156f,0xf3495a1,0x2341,0xe2192b3,0x0,0x7144bb414a7,0x1931,0x1500,0x0,0xd3b1550,0x0,0x18dd,0x9d21350,0x6178bca93c4,0x11eb15dd,0x13b51576,0xb8915c6,0x7580d2f1692,0xc919788,0x0,0x13ae,0x36906118a63147a,0x10de970b,0x1906,0x1623,0x12ae,0x3ad462acc1914e5,0x1010165d,0x7088aa5940b,0x0,0x0,0x1445,0x1333,0x144a,0x67e8af715d6,0xe221a25,0x7ba0c1415e6,0x804cfe51250,0x58d89eb13be,0x0,0x39a06ac8b081526,0x1d38,0x147922273fa27160a0f13ce,0x1427,0xc4d17cd,0xae512d7,0x9b68d201546,0x8cbd1039579,0x420e678ca0592ee,0x0,0x156d,0xe8b1361,0xea196e1,0xcd414c2,0x20153f446160a851355,0xe01991731c458c0a4613f4,0xd959a5e]

private def pack20 : Array ℕ := #[0xbc816b3,0x2c8057f0a8712f2,0x1a4333d65bfcb651418,0xa9c134a,0xbfe949b,0xf4892f6,0x36c860acb049295,0x306e5b20990131b,0x579497092cc,0xe3c94cf,0x9fc8f1d95fd,0x175c,0x1817,0x80a4cef1347,0x12ed24a54100708ca3c93e5,0x706caa214d1,0x1310,0x7844ac7134d,0x11469e68,0x45967ff4d01959a,0x1fab,0xdbd1376,0x14ba,0x1454,0x239d3b26657899b1221,0x4f2a6588b27938f,0x12ff,0x7694984123c,0xa609445,0x6fc0b2795b3,0x0,0xb0712df,0x7784b5d92a9,0x7220cec1437,0x12441a28,0x0,0xa0dcaa9947e,0x0,0x5d44b6f1622,0x1fc9,0x130f933b,0x7acce6098a2,0x350a54e4a63140a,0xa6c13ff,0x14ab,0x1400,0x16f4,0xbd892c0,0x18f430485c34b6315e3,0x142da09f,0x7180cd193e8,0xacc9494,0x1a5029ea52b89f493cb,0x12829e87,0x46c08d28d24132b,0x2f8e595cabc9574,0x28a13fea6934ab114c7,0x1584,0x18b7,0x50fc9b0935c,0x13449bc0,0x28813fa85988aa8154c,0x8254ab3150a,0xa3a1305]

private def pack21 : Array ℕ := #[0x66a0be916ce,0x4cd28e4099c1334,0x5630a9012f2,0x0,0x5794a6e94b6,0x85e0d3716b1,0xd0698012bd651749ba12ee,0x100d18c0,0x32d862c89e692c5,0x7510c2b14b1,0x5ae0af493d3,0x67b4bd216a8,0x169a,0x4f126460c5c957c,0x141a9a48,0xe2f94e6,0x11799705,0x22972d425684a5f1364,0x12509726,0x2e865cb8a2d13f1,0x14ed,0x453a58489c492a6,0x2f685b3ca901477,0x0,0x70d0bd49454,0x474a8b409fd13aa,0x2cee52dc98412f6,0x0,0xcf8123c,0xd9a1876,0xa2f9427,0xcd81621,0x15de,0x27fe38906470b98965e,0x120f920f,0x5e60a0493fb,0x1c2d,0x1519,0x220739105da8b881627,0x245b314e5f44b1514c6,0x1a15,0x525094d9286,0xd3814f8,0x224335de56e4a0912ae,0x16e4,0x0,0x1301,0x6394c70181a,0x5d58a3e93c1,0xd421451,0x0,0xb669353,0x6874a9f1309,0x4a406ae8bc21490,0xc6a93a9,0xfb7169d,0x2eb45a9097e92fc,0x1a62,0x6d20d87136f,0x1f7e3aac6dbcd319229,0x3466550897112c2,0xc2513a1,0x18f6,0x1063984b]

private def pack22 : Array ℕ := #[0x0,0x0,0x212a35726758acd13a8,0x7abccf593f0,0xff11887,0x179b,0x1345,0x14e5,0x112192ae,0xff119d632d86238ac1939d,0x1696,0x140f2372,0x0,0xd6b9968,0x1390,0x4992691cc9f93e8,0x1b2b,0x83e0c5f9750,0x7878a7013e5,0xe8a17e7,0x48e66e34c8995d2,0x1061167e,0x380c5848a5993d1,0x70a0a8e12dc,0xa444e8d99de,0x1eaa3b40605cafb954b,0x12de,0x139d,0x26f9,0x1b8835e269689ef9333,0x1853,0x184c,0x14a51691,0x102318d9,0x0,0x15ea,0x139916ba,0x18e6,0x7df8d3e981f,0xe2c13d4,0x37ee591ca5113d5,0xb6711e1,0x1607,0xd2018ba,0xc341410,0x6f5c9ed1367,0xd5b123b,0xc8f1512,0x1650,0x4ee458a8b08931b,0x42d27074dd51a8c,0x180b,0x1666,0x2dd25b6ca0913f9,0xfa89e94,0x6bdcaf994d2,0x15bb,0x0,0xea39c7c,0x18df,0x426856f0a1f93a3,0x1738,0x1463,0x7478bb594ae]

private def pack23 : Array ℕ := #[0xf8e1735,0xbb8141f,0x15c6,0x20ad36466c18d20195c,0xd0d951d,0x0,0x0,0x446e7a54ba21703,0x1803,0x7ff4cae1557,0xceb1782,0x12eb,0x9d41237,0x5d10ab3153f,0x8e74af5956a,0x28bd,0x40a06ff4cd699a9,0x1327,0x2ff0599ca8293d3,0x26a5,0x1e38,0x67a4aba12c3,0xaf012ed,0x138e,0x13ad,0xd24135c,0x0,0x7130b0f95a9,0x73e0de899f72c4457e4a829300,0x1c8c349668a4c2395c1,0x0,0xd1a1926,0x35c050289f092ed,0x69d0c1995b4,0x445886e4edc1da332245f00b6495a1,0xfd314a1,0x106a1a59,0xc65139c,0x246337406e2c9fb13e1,0xf0f15ab,0x7d40f5e13ba,0x16b2,0x2104,0xe03145c,0x0,0xdfe9399,0x145a,0x7304b5194bf,0x100f930f,0x17c8,0x1bdc,0xe4e9aa9,0x16e8,0x3bbe62d4ad813da,0x7e60dc6144f,0x13df,0x30785f24add94d0,0x378e5a74a0e93c3,0xec019742af2506897e1237,0x1615,0x758ce1117b4,0x0,0x1684,0x1665]

private def pack24 : Array ℕ := #[0x1b4b2bea56709d61345,0xc141403,0x11c89866,0x121e9a1d,0x1737,0x1add,0x164e,0x132e,0x1c67,0x18c5,0x10cea0ba,0x57509821291,0x21e0,0x0,0x14589f853d446088a851413,0xc1593bc,0x39406f44b0b12cb,0x102816c2,0x134c9811,0x1613,0xcdc93fe,0x3c705db0b4494aa,0x9018c28174d,0x809d011980a,0x15f5,0x1ce1,0x0,0x3c1e782cc4817a1,0x13d220633fee6874b0f94af,0x44186b24a1c93e1,0x0,0xb3c1589,0x10611e4b,0x189f,0x21eb2fe05be8b7215f2,0x1156197a,0xf551c3b2d165904a741422,0x18e5,0x19c7,0x6a10cb39762,0xd119473,0x28a650667ef4e0d96cd,0x0,0x339c5a44b2a9343,0x88c4a6692a5,0x1347261b44348814d019362,0x0,0xba8143d,0xe961b86,0x1528,0x11401295,0xc50181c,0x106a1713,0x5d0098812b8,0x140e,0x3424667cacf1589,0x6370bfd957c,0x41b662f0a94148f,0x1771,0x9c31371,0x5a34b021364,0x1631,0x60ecaac9496,0x1c3538266d28c47150d]

private def pack25 : Array ℕ := #[0x909912093ec,0x1637,0xc20936c,0x6874b3b12f5,0xd439838,0x5cfcb99966a,0x12e4,0x1a26,0x7a88d3e9620,0x2f2a5860a8d92ee,0x15c5,0xc0712c3,0x7228c329384,0x1cc833f45b80af49400,0x3bc066a0b5593ad,0xa8914a1,0x4a4493d1265,0xa059282,0xde417902df2524ca0f12d2,0x142d145b,0xb17957a,0x5e8898492e0,0x3b727138a709432,0x9908f3c17cb,0x1417,0x1457,0x17de,0x210734f065a8b4295c0,0xd9215b7,0xbff923f,0x0,0xba913a8,0x10ca94c2,0xce318ba,0x17df,0x62c0b5f15ed2a904c20950929f,0x14431839,0x0,0x8de8a9a13e2,0x0,0x99b8ce89621,0x2865,0x524c4c709789221,0x6a70b519461,0x8fc11ed965d,0x132694c5,0x138714c4,0x6bb4c42127e,0x3a8e51149be1252,0x9158fde92ad,0xcf9144a,0x28ab,0xaff95dd,0x150a,0x5e949f69378,0x9a4cce8970c,0x6a48ab213e7,0x643cb1192f2,0x0,0xec69863,0x9a61308,0x5bdca49140b,0x1c07,0x120b9b75]

private def pack26 : Array ℕ := #[0x180d,0x342e61c0a6f945c,0x0,0x0,0x1cab,0x0,0x225d,0xa079315,0x7448d499445,0x126d,0xe78196f,0x108091f7,0x1ce4,0x27eb,0x6154b74124e,0xf749c9a,0x1acc,0x1fa9,0x312858f4b18944f,0x0,0x0,0x0,0xb68167c,0x13c8,0x18fc,0x44846ff0dc49b0d,0x131a,0xdfa1645,0x209d3c3861b4b72155a,0x90ccd561734,0x93c8b151503,0x19dc,0xe021342,0x44367960c4a132e,0x116d1412,0x13f315c6,0x0,0x7708e2014ec,0xf3f9a22,0x140793ae,0x14ce,0xdd51400,0x719cde114bd,0x97dcbca1419,0x12b1,0xa2213d1,0x693ccd512a5,0x102598e42af852dca239335,0x0,0x196b,0x0,0x3c665b30ae8928c,0xc901545,0x65ecba995c3,0xeeb9430,0x18cc,0x649cb841316,0x1ac4,0x5cdcb72961a,0x715cb5a14de,0x55509f512a2,0xc56186f,0x14cd,0x6984d1f92f1]

private def pack27 : Array ℕ := #[0x288d3d9a7ae0b5a93bd,0x0,0x146f,0x6ec0cef93d3,0x150a,0x3e6662a0bec93c4,0x0,0x0,0x0,0x15c1,0x2858,0x19d9,0x13bc,0xa35ca7a11e4,0x2b8c56ccac51553,0x11c61abf,0x146e,0x26bf475883b0dff9625,0x17fd,0x85d0f7a18a7,0xdee1634,0x0,0xa53949e,0xa2b93f8,0x120c1582,0x6eecc219382,0x1c7c,0xd21983d,0x57409dc936a,0x162b,0x9dd0de29823,0xb189625,0x197b,0xcca1655,0x160b2be84fa099b1332,0x7004a539419,0x0,0xbbe143d,0x0,0x6a30aea13f0,0x1424,0x131b,0x162f,0x0,0x36cc5e40b0d15a7,0x1403,0x8220b9594c4,0x17d7,0x1112194e,0x22e1,0x27f8,0x1443,0xc0d973d,0x0,0x366261eca9b9454,0x1449,0x2af45494a7f13f0,0x6644b8d95aa,0x712cc8c95a8,0x1665,0x0,0x9144d5515202a0650f49f512a6,0xd199390,0xac9944d]

private def pack28 : Array ℕ := #[0x0,0x88e51071892,0xbd012e8,0x1bce33f45b809e093bd,0xacd13d3,0x0,0x1524,0xcdb16d6,0x13fd,0xd7495a6,0x349a5d4c9d513a6,0xce0952b,0x1d6c350055cca2e13d3,0xc6895a1,0x43a860d4bc11585,0xb2313e6,0x1ee5,0x420e5a849c4931e,0x1029956a,0xa229284,0x399a548c9a09303,0x7100de69649,0x3c765bd4ae714c2,0xdb2981e,0xa3053ef15cb,0xd1419b52b68567ca189323,0x14dd,0xe5717a6,0xbda97a0,0xcd19622,0xd68961a,0x13ba1a96,0x15f22b3a5620a3712ab,0x181b,0x6534c5c97ec,0x159c,0xbf213da,0x4e8e580cade9475,0xaea15c6,0x106017cc2bf4560caba1384,0x0,0xfbc16be,0x6a4c973121e,0x82c0eac95b4275a4dac9ae12db,0x1ef53b525f00aed95d9,0x17982d34555ca8914a6,0x4fcc8418a8b9505,0x8fe8bee131a,0x125ba05a37226654a3593e7,0x1ca9,0x7bb897f92ed,0xc0795c4,0x177d,0xd489415,0x8238b0f9593,0xb6a12ac,0x1780,0x62ccb6a9641,0x0,0x0,0x147c,0x70b4c8d169b,0x0,0x1bf4]

private def pack29 : Array ℕ := #[0x10059643,0x63b0a66936e,0x8fccb321406,0x6770a0692f0,0xef99b9a356e59a0a159263,0xb6a12b5,0x1bb1,0x14a1,0x14441982313e5140a27921a,0x0,0x74a4b4e960e,0x349a5d24afc95da,0x1338152f28c44da891b920e,0xdcf1504,0x3aa06010bc893f6,0xc1a93e1,0x7080bfe1678,0x7294d121a20330c51d49d312ec,0x203b374a6ce0b8a16b4,0x8f9907d16de,0x6820af21460,0x509c6ffcc061808,0xf119cc034c067d0cc6949c,0x439c7b88a63132e,0x11f71d1b33305e28bba92cd,0x131b19e7,0x6afcd541848,0x2347,0x6c0cbc014e7,0x2fe04f549ab92ad,0xc53952a,0x1c452f945d94b851627,0x0,0x0,0x989125f,0x68b4cdd15b2,0x0,0xb659543,0xb3995bd,0xe0b9c02,0x0,0xa59932b,0xac1945b,0xcef97b1,0x38fa70dcac814d4,0x129d,0x18b4,0xcb993f4,0x687cc2f92bc,0x1898,0x23d333ca57dcad712d9,0x0,0x77c4de89647,0x24952ed25a00b1792bd,0x438086ec9cb12c9,0x1105949b,0xcdc97b8,0x659cb191610,0xe1f1371,0xf0292a9,0x0,0x141a,0xa4213a7,0x9180df69443]

private def pack30 : Array ℕ := #[0x1cbb,0x115a158f,0x185c,0x7b5cb8d14a7,0xfca1aa3,0x7bc0aee1377,0x1644,0x1502,0xebe17dd,0x7360bf2152e,0x6a1cc4a9537,0xc6e9322,0x5f40ae293ce,0x16e5,0x30de5f0cb3e931f,0x8268c4216c5,0xbdb164b,0x474661d4a6694c8,0x0,0x11be1ba9,0x0,0x862cfda92b0,0xd2d959c,0xcc898c4,0x301259dcaca139b,0x14129dc8,0x94749c2126b,0x6b68b5e93e5,0x56aca2f937c,0x6ec0a0313f0,0x0,0x328e54a89cb9298,0x180d,0x1601,0x5e40a4a13ce,0x5cbca9e1312,0x1927,0xa7e93e9,0xec21ca1,0x2400,0x170f,0x12e5,0x6db0d44938c,0x1412,0x0,0x1c37,0x159c,0xc2991fa,0x0,0xd6a9a1f,0x102c9384,0x7028d27963b,0x0,0x1685,0x11f09e41,0x67c89cc9388,0x1bde2fac581099e92e8,0x38e26020aa3946d,0xce89856,0x246b,0x3c1a72a4adf1343,0x141d276f34b25d18af81486,0x16f1,0x2253]

private def pack31 : Array ℕ := #[0x1bf535225360a259376,0x9888cba1464,0xb8794d9,0x0,0x17b2,0xdd21afe,0x2267,0x1519,0x292e,0xc7313b7,0xc2417d5,0x19a6,0x9c58bb69426,0x1264a3e6,0x36f86348b1815bd,0x0,0x8d48af593ae,0x0,0x0,0x70fcafc9586,0x11be13d3,0x0,0x1a9a2f0859d89ac1339,0x3c606b14c181485,0xf779b47,0x81a89f6133d,0x469e5b58a2f1422,0x7060ba7166b,0x1cd7399064a8ae315be,0xb3d9607,0x40e26e00a5f1372,0x5efca9b1453,0x6584c3e166e,0x13ef,0x1601,0x8fb8ad39557,0x11151664,0x0,0xa2993e9,0x0,0xaea144c,0xd2412c7,0x6ed8c7c17f9,0x3bea7258cdb952c,0x698c9de12dc,0x60c0ad41388,0x1ffa3bb46678b7015ae,0x5e7c98592e9,0x17d4,0x1673,0x378460d4a0c1396,0x13b2,0x17fc,0x145b,0x156f,0x1551,0xbfe15e4,0x0,0x41926328c5a956e,0xa8c9339,0x15e4,0x56b4a8014a1,0xf5893ed,0x66dcc989930]

private def pack32 : Array ℕ := #[0x413a6b9ca101351,0x204b,0xbd314aa,0x179f,0xe7a95b8,0x243d3c6660a0b4c13d6,0xb77958e,0x226f36a467c0bd6928a,0x7fb8feb9fc2,0x7624b081561,0xf5f1807,0x193a31905f60afe1595,0x8b5ceeb161a,0x407a6dc4c7895a027244df49a492e5,0x863caf795d9,0x129416b0,0x14f2,0xaf99388,0x13f8,0x5fc4bbf15b8,0x309a6064b3c92da,0x13db,0x1f53,0x5764ab3144a,0xb1a95c2,0x15db,0x14a0,0x8a94fff1794,0xc2893f4,0x6650aff13c3,0x109f9d3a,0x0,0x9ddcb1c93b9,0x1489,0xf9398e7,0x2400,0xc33979f,0x0,0x6ec0d6694a0,0xfed9ce8,0x1a69,0x67e4bec970e,0x7084de895f028784dc49679288,0x770ce6f1ad0,0x13a5,0x6e40d3195c1,0x19b92f1a4f6096e9224,0x162c,0x0,0x7814c5a9581,0x12379da4,0x68d8a0a138e,0x1c22,0x37da510c9d79369,0x895ccb195bd,0x7938ec21267,0x7210d051560,0x223c,0x5db4ba593a5,0x1c36,0x14151ad5,0xbd29525,0x13d5,0x5a3ca4a145f]

private def pack33 : Array ℕ := #[0x14e5,0x37d056349ec130d,0x0,0x6150ae01477,0x1ca236f45e209be92cd,0x67409df137a,0x488a7eacbb4947d,0xb7093a8,0xcb117b1,0x3d966c90969125f,0x3b266ef4c8b18e2,0x8dbce1914cb,0x34a05664a6612d9,0x72ccc861509,0x1397a42d2fa25bf8b65155b,0x855cd0d12b3,0x60e0a8392c5,0x1562,0x15b9,0x14a897b0,0x61c4aa792ef,0x140496ab,0x0,0x139c9598,0xb2c9337,0x4be27c68a979493,0x133d,0x1954,0xb59129c,0xbfb1317,0x0,0x0,0x149a,0x6af4c1795de,0x523e6090aad1530,0x8014cba95a5,0x200e,0x8ed0efc9756,0x4e0e7a94c7917a6,0x5700967125b,0xefb1b03,0x43386f84d699437,0x7234ac714e3,0x5fe8b531602,0x18eb,0xbf3164e,0x1879,0xaee948e,0x81ccd45932e,0x0,0x11bb9661,0x1286,0x8ac4fff9e5b,0xcab95cd,0x2082,0x1edd2e6c58a8a121317,0x2412,0x483c79b8b9f93ba,0x8730d0417ac,0x1430,0x113399e3,0x8818e2b14ac,0x11ff17f0,0x1716]

private def pack34 : Array ℕ := #[0xafe15ae,0x1a1f,0x21e6,0x1673,0x5c989f212b2,0x0,0xc5b95eb,0x137e,0xba6943d,0x53a4a179291,0x63049e99352,0x16a2,0x68e0c761535,0x778cd7b9731,0xe391436,0x0,0x194c31b26080bee1324,0x3796637cbad1282,0xf0a1718,0x403c71e4bcd12d7,0x232d2e685b0496012ab,0x3a8855e0aa11475,0x1500,0x0,0x0,0x1326,0xf911e4d,0x0,0x19be,0xab69389,0xb5893f3,0xbdf12c7,0x67f4c55952d,0x0,0x5deca4c92ae,0x7a38ad312a4,0xb499315,0xbcf93dc,0x1634,0x1c7636285330973928d,0x9a712b1,0x6f50a6f9370,0x5f60a0e1369,0x0,0x1dd0,0x19bc,0x70e8bf714bf,0x0,0x44b68534ddc1462,0x8c1ce0412d3,0xd111601,0x0,0x3e6a7320bd195bf,0xe529802,0x209d,0xc11138d,0xd5813a7,0x18fd30c65e00af512d7,0x6400b5c15df,0x1495a43d2e385a2cb0512f7,0x2eb45bb0afc15e0,0xd2698d4,0x114099912dd052809e993c7,0x4e2663b4c4c1473]

private def pack35 : Array ℕ := #[0x2e2c55089f013c8,0x2846,0xd449779,0x8a20e5396d52d0058d8aa993b3,0x22d0,0x13171b5f,0xb749318,0x123b,0x16bf,0x7788ee01a97,0xe7694e9,0xff09da036b66978c961384,0x104f1eef,0xde51420,0x6b54b2a14e5,0x371066c8bc41714,0x204632165710a5e139c,0xce61459,0x71d4a1e12cd,0x128199422f8a5258a4092bb,0x6244b799367,0x8dfcff817b4,0x0,0xad694ef,0x14fc,0x491c6260aad93a7,0x32a2509ca09120a,0x0,0xdf91743,0x2276,0xc341739,0xbec948d,0x6768bc0969e,0x1263937f,0xbcc1650,0x80e0b0215c1,0xab49486,0x8ad11579237,0xa5e9463,0x40ee7880cd6163427d84e709ac9330,0x0,0x182a,0x0,0x797cab5941c,0x6958cc61360,0x6230b091607289c51309f29303,0x11781607,0x12189353,0x126e983e,0x90c8beb93ef,0x15db,0x1609,0x279c4e209b8935c,0x1e68,0x6028bf816a6,0x0,0xb3a1671,0x7140bc113d7,0x2be45760a94948e,0x42d46310c611371,0x145c,0x156a,0xb961426,0xb5b95a1]

private def pack36 : Array ℕ := #[0x7ddce3212e8,0x0,0x6030b949514,0x494c8cdcc78149f,0x10639d5f,0x28fb,0x0,0xb1f9398,0x13f69eaf3b6864c09f892cf,0x4dc6840cb5f954f,0xa408ea794d9,0x12ff,0x1718,0x1eeb,0x9ba8c5a938c,0x276f3e345e68b4b1692,0x243a,0x177a2b785620a611350,0x169d,0xd339375,0x891111116d2,0x13a4,0xbf316c5,0x0,0x69b8b98957d,0x0,0xfde135e,0x0,0xbf8130d,0x0,0x3b48709cae41443,0x0,0x0,0xd509a8c,0x13b0,0xed49d36,0x1242,0x188930e85fc8b4995d6,0x6c1ca3e1447,0x1fe0,0xcfb97d7,0x0,0xc77955f,0xe451c81,0x292e50c65f84adf933e,0x24c6,0x8098d331347,0x0,0x138b1391,0x1b9c,0x3c1c5f7cbe99345,0x2006,0x3c286b20d63197d,0x0,0x8410c1a95bb,0xef712a4,0x1bfc316062b8bb29452,0x132e,0xd4d17c7,0xd2414bf,0x0,0x1331,0x16f2,0x1ceb30605e64a6494be]

private def pack37 : Array ℕ := #[0x14fb,0xe361ba3,0x9f90cf59339,0x3e1c6b4cac093e3,0x7ee8c5d959a,0x33165550a7093e4,0x9730be9944f,0x1a1c,0x1c26,0x622099e12c9,0xd8c989f,0x0,0x0,0x1d5d,0x1cb9,0x485c6954c3f9636,0xca813a8,0x0,0xfe41aa1,0x906910b1853,0x0,0x13ef,0x56e0a2d1377,0x3f064e449c192ca,0x6cf0b9b9387,0x0,0x0,0x2299,0x343c6490a06931e,0x130d,0x3b125f70b889264,0x13e0,0xb259399,0xcec16e5,0x15c4,0x75a09fb12e0,0xf1497ac,0x5f00b0214cd,0x5b0cab31462,0xbb7958d,0x5804a7212b4,0x63409f613ab,0x908d1d814ab,0xe529802,0x3cd85e84aca937f,0x76b8b5c1654,0x1105a198,0xaf51508,0xe2a137d,0x62a4bc0943c,0x13991681,0x70e4b5612f0,0x0,0xe28927a,0x0,0x0,0x111a98af,0x0,0xe2c1767,0xbf992ee,0x0,0x9639251,0xce4169f,0x89d8c9a14ef]

private def pack38 : Array ℕ := #[0x33505b1ca9a140b,0x1fa3,0x0,0x6320bb8171c,0x2f2056e89b8931c,0x1d6c389c58bca8993b5,0x5750a6f92b0,0x61f4b58159e,0x15a3,0x1b542bf45264a0b92fb,0x6fe09de12c7,0x1386,0x138b,0xd6493e2,0x8258c2294a0,0xaac9525,0x0,0xc58934b,0x1e7e,0x322e4d049869276,0x11eb93e3,0x0,0x833ce5814a0,0x155d,0x10df9834,0x0,0x3d6e6a60a721471,0x115a1345,0x1c842c3857d4a739221,0x38646808b509431,0xd0594ee,0xed897f6,0x18a2,0x10121d12343462f0bec930d,0xa44cbf992d6,0x6e64aef14d0,0x168a,0x900cf2d93b6,0x137d93df,0x1ef7398a5f5cbc296ba,0x176f,0x87ace219499,0x47c469c0c87961b,0x4946843cd56956d,0x1619,0x7db4fac1be0,0x8728c2c1742,0x228b325c58889ec1365,0x1a7f2cd45330a651401,0x6720c6d18c4,0x3fa66ce8ca41879,0x786cc359716,0x2428,0x225d,0xe321661,0x700ccfb97e12ca650509bd9331,0x442077ecd5b1438,0x157b,0x11039d26,0x1e56,0x6f8cc7a1220,0x11fa99bc,0x50e29130d8712c7,0x28af3fce70f8c4e9494]

private def pack39 : Array ℕ := #[0xfca16dc,0x1719,0x13ed,0x134b94bd,0x237729304e889c6129a,0x10211622,0x638c9c112e9,0xeed12a5,0x166f,0xf15140a,0x16cb,0x318661b4b3d14ec,0xc0895b3,0x686cb3b1339,0x1d2a,0x5aaca3113d2,0xc0b939b,0x164e,0x15fc,0x1411,0xc8f984a,0x14c4,0x2d525a509f213bb,0x13be,0x7bf4cd8993e,0x138c,0x168a29465244a3e13fa,0x5f2cb879564,0x7394c3b953b,0x622cbe61266,0x99a92b1,0x14f7,0x1889,0x91acc5d9673,0xa4b90161ec8,0x12df,0xd5594e9,0x1b68,0x271639605e90a8314fd,0x567ca8213e7,0x4718624cb1b935a,0x6540b681585,0x38b06d289dc12e5,0x1d04,0x85d0a0f9311,0xa5c136d,0x1932,0x18402de05b44b511397,0x457a6a68a309458,0x13ae1c95,0x14e8,0xa6c12fa,0x18f3,0xd3e949d,0x3bc87270bd592d0,0x144a,0xd3096db,0x6c80a5213dd,0x1bcc35085904ac99422,0x9841262,0x146b9486,0x16a4,0xe669429,0x155c]

private def pack40 : Array ℕ := #[0x9afcdfa95de,0x144095c3,0x1965,0x6304bef97bd,0x80d8cee96ea,0x99a4b5d1558,0x8ae0c761356,0xb5495c7,0x7878aaa14d2,0x0,0x79a0d2196c2,0x0,0x1672,0x133f,0x9150e2814a6,0x19ed,0x163c,0x0,0x4fd688f0f949c69,0x7a2ccc8931d,0xffc9424,0x0,0xd6e15ef,0xa09ce399a15,0x7320cb8144d,0x3f2a68c4c3013b4,0x9eb93c0,0xf6215b7,0xd5813ba,0x6978d1a9487,0x0,0x202b3f7072b09d0139f,0x18af,0x69d0c0e93a9,0x336c6080aa4149e,0x8d7cf099da0,0xc701418,0x185c,0x19532eea52c49c49330,0x233a,0xe7696c8,0x1318,0x66e8c2c973b,0x0,0x0,0x46545b8c9a0930d,0xdbf198c,0x49267014cea1860,0xf989e4e,0x14cb,0xcb31774,0x17bc,0x3a3270d8ab7948c,0xadf92ba,0x0,0x7790b5713f8,0x59e8ad29378,0x13a7,0x6d48cba15a4,0x1bcc314860c4a4b1422,0x1492,0x76dcc4e12ed,0xd62175c2c4e54549c61362,0x836cbda1754]

private def pack41 : Array ℕ := #[0x10cd127a,0x2246373e5a10a9a93f5,0x1d8b31585ec4b68940f,0x3d866c00a9e144d,0x1f82,0x1247131d,0x3cac5da8a5c93bf,0xc741633,0x0,0xfef9917,0x3c6e70f8b551494,0x5da4ae512d0,0xe9a186a,0x1dc7,0xe209c1f,0x3aa26f389d912ff,0x6c70b29138a,0x188c,0x1c84,0xcdb1409,0x19b9,0x22ca,0xc8d11ed,0x2024,0xd3f97a1,0xb1a1574,0x200b,0x147f,0x63349ef92c2,0xc7f97a62e664d70999131d,0x77ccb381310,0x7fa8b271267,0x82acb5a9505,0xcee96e7,0x253536ea6d80bf41398,0x7748a1b1369,0x1e932b9e54d897692a6,0x6160b43967e,0xae814cc,0xded9742,0x688c9a4931e,0x2030,0x0,0x6a48b081599,0x4a0070b4c0594e3,0x7860d0199aa,0xc089315,0x1075187a,0x7ddc9ac9232,0x203437ae5faca8914fc,0x15f9,0x91e4a3a137d,0x14a5,0x1e1c37384be89721235,0xc4215ce,0x0,0x132a,0x0,0x513ca1813c3,0x8e4d1581863,0x6788c921603,0xc85955f,0xcdb9237,0x1c1f]

private def pack42 : Array ℕ := #[0x9070d109475,0xb7f1419,0x448c588ca34934b,0x7dc0d03963c,0x129c,0x18a92e2e58d0a73141f,0x0,0x5d68b271424,0x2219,0x12029e2b29fe5148a0e127c,0xae694a6,0x2018,0x4188665cae512c8,0x87b4e0993be,0xe5693b5,0x0,0x9e993b2,0x22b8330051fca1b9379,0x218442de6a54ad0959d,0x1231,0x24a0,0x0,0x8f2c9c49385,0x87a8aee94a9,0x1786,0xfb596b3,0x10d99770,0xb1e13c5,0x18f3,0x7e50bb2949b,0x304c55609f99310,0x83e50469424,0x395c5b6c9a392e2,0xebe15f7,0x0,0x1ee1,0x1e203b5a6a58a8b9448,0x21ab39d461d8b5112a6,0x8d90c4e95a1,0x17ab,0x1c08372a5e50bbf92ff,0x35a45e3cbb9165e,0x5f98b641685,0xe24996731485e449c09279,0x0,0xbfd14eb,0x1a14,0x34625a30b271579,0x1711,0xf4a93dc,0x0,0x1562,0x2caa57a4a3e1318,0xe3e94d3,0x2012,0x74f4c741875,0x9e893c5,0x71ccc0694c6,0x2569490c6bb8cfb94e4,0xcd017bb2da0597492e1247,0x18af,0x0,0xc6b17df,0xb2592ca]

private def pack43 : Array ℕ := #[0x7f74b4b92c2,0x241c,0x1e31,0x102e13d9,0xdec95f5,0x1825,0x148c,0x47e68fbcf221871,0xd4999c1,0x82b4ce2935a,0x0,0x1412,0x90bcdb0187b,0x34026340c0297ad,0x7750e641b9d28d04f189dd1283,0x0,0x9238d6616ad,0x16b8,0xdde1ab0,0x0,0x7be4c5a1495,0x777cd179678,0x1681,0x5ca8b1795d8,0x1ab1,0x13ff27e9378e53a0a30141d,0x16b4,0x104d170f282e4e009be9357,0xc4c9657,0x97992e892d0,0x1432149c,0x3c006354c2c14b8,0x0,0x63d0c4e1272,0x264c,0x37d05e18b20130d,0x3bbe6034aee130c,0xf501684,0x1449,0x65a8caa956e,0x3efa71c4de393c4,0x1c88,0x0,0x0,0x14129a5933a26740a9b9345,0xe0d9282,0x1e25,0x10009846,0x130693d0,0x1a03,0x381a6320b9c1652,0x162e,0x6134b9193bc,0x10471853,0x16b0,0x3ebc664cc5393b9,0x65a0b1a950b,0x3cec5ae8b1d9353,0x6644b201385,0x6bd8b4793d3,0x117b9750,0x0,0x8edd0d61428,0x349668fcc6f126e]

private def pack44 : Array ℕ := #[0xb2e9393,0x63b4beb95d1,0x219f,0x1827,0xcac97d6,0xb6a93b9,0x167b,0x188c,0x15be,0x24ab,0x1463,0x9e29352,0x0,0x2293,0x10231f63,0x16f9,0x0,0x0,0x63e89d7133b,0xb6a1540,0x103d97bc,0x1ef9,0x353261e4bd716e2,0x9941301,0xf3193ad,0x16c4,0xb3094d1,0x3d9860b4a8d92b8,0x18c5,0x14a7,0x12b9,0x59289ab9303,0x224135b45ab4b4d133c,0xc1a93f9,0x7624ce894e3,0x0,0xfb59482,0x6dfcd8b1327,0x38786dc4bef97b9,0x1284,0x18ec,0x1474,0x72e8ae2932e,0xa3a9376,0x5cbcb6a1534,0x6b0caf01585,0xa3c13ad,0x0,0xbf09517,0x62acc14136d,0x145e,0x1025951d,0x5724a8b141b,0xc289379,0x0,0x1e33,0x779c97f1203,0x58e4ab61379,0xaf915a9,0x24cd,0x6f3ca129362,0x0,0x401a68ccb0d13da,0x0]

private def pack45 : Array ℕ := #[0x1cb5,0x5990af7953a,0xefa981b,0x18b5277c4db099192a1,0x1865,0x141313d7,0x3f74573c9d29386,0x169d,0x3ca25934ac0132a,0x9838daa1b3f,0x13b7,0xfe99384,0x70e4d1999262ccc51149b4135a,0x27ff3ca855809c71308,0x517c6ee8c679460,0xedd9d0c,0x20a5,0x1348,0x9b69248,0xcc9142e,0x7a689b712fb,0x86389e51396,0x112594d7,0x1583,0x7208c4d14d8,0xd1419b5,0x80ccc4312ac,0xc8c9484,0x3c446decb3e93b3,0x42267570c08179d28d04f389ce1387,0x1514,0x482e604cb8093ee,0x1851,0x1efb,0x5328a011210,0x0,0x7df4b1c93b7,0x1933,0xecf92b2,0x1d2730985cb4b2514aa,0x16e2,0xb0115e6,0x6e1cc97184b2a984ff09ee9356,0xbcf1292,0x33426514c2d97b6,0x0,0x5c58b1995e0,0xb7b15ff,0x6bb8bc493c3,0x33505f84a6e94b7,0x0,0xa6f13e7,0xc6b15b3,0x17902b924a8494f922e,0x0,0x68e4bda13b2,0x145e,0xd6c17e1,0x1b97,0x710cace12ea,0x1788,0x6300b2915c9,0xcbf95cd2a3c54249911266,0x9d60cbc1323]

private def pack46 : Array ℕ := #[0x614cc1d120c,0x0,0x13b5,0x44926770c681584,0x163b,0x0,0x1731,0x7f08be216b8,0x1bb4,0xba7132e,0x1519,0x524ca2f9427,0x6670c2f1681,0x6a74b5c95cd,0x0,0x7ea8e63934e,0x7288b231317,0x2fd05514a5093b5,0xb7f147c,0xcf119d4,0x24ce34105920ab6132d,0xb8393ee,0x2386,0x17bc,0x456c6708bf8176a,0x19e7,0x10b71aa8,0x14fd,0x501055c8aae94d1,0xa314c3c97cf,0xc481373,0x117e1255,0x25f0,0x4d5a5984b2f95d8,0x1823,0x124e1a2d,0x1ae2,0xdc71447,0xcce9903304058a8b0592a9,0x450860549a01323,0x6328bde15f0,0x197631145fe8b4c1680,0x1974,0xd1895d4,0xdb313d8,0x140e97b62ce45788a401468,0x12c2,0x6064acc93f6,0x2dfc58a49659281,0x2201,0x0,0x3f7e7bd0bc69789,0xa731411,0x78b8ec81cad36f86178a239260,0x9ef9321,0x1da7,0xdab97c9,0xfc7961c,0x14c0,0xea49585,0x710cc9f9828,0x65b4ab01404,0x20b3,0x9b692a6]

private def pack47 : Array ℕ := #[0x115899e2,0x1451,0x907cf4d9c162b3854e89ae133f,0x1e02,0x158f,0xdcc1b83,0x5684a239322,0x1bea,0x0,0x6600cb593c4,0xdff1573,0x81e8e5a93b6,0x1879,0x15b5,0x6798b3a135b,0x1838,0x7720b309435,0x139d,0xa2e12d7,0xcb4155d,0x422e6ec0d261261,0x0,0xc6518c1,0xcc895d9,0x7bfcddf960b,0x6bd8d161483,0x64b0b5916ab,0xe6117792d4e4f049cd933b,0x42ea7604cd393f3,0xc6f14f4,0x12691493,0x1aaa2dce5b98ace12db,0xdb4933b,0x81d4a1412dc,0xdbb96cb,0x6240a679384,0x0,0x0,0x195f304452cca18131c,0x1678,0x5a44a289411,0x1389,0xb051546,0xc4917cc,0x0,0x2017,0x0,0xb3d15b4,0x11eb9a0f,0xeff973a,0x1785,0xd29120a,0x1666,0x0,0x137f,0x0,0xaf3139f,0x14e6,0x19da,0x6f08d45972d,0x24a83f7460b8b9b140a,0x696496b92ce,0x8470bae1747,0xeff150e]

private def pack48 : Array ℕ := #[0x8a40a351415,0xc209772,0x480e8f0cd2e135a,0x27b2498c5f08a6b92f6,0xf029914,0xe56924d,0x21ab,0xa4ad02e13fe,0x839cd65959a,0x19b9,0x0,0x13899e44,0x6d78c5995db,0x706cbd094a2,0x18f6,0x17dc,0x168c,0x1a2a34065e0cba59285,0x162b,0x15c4,0x8200a3a1342,0xd4b9533,0x1efc,0x15ff,0x0,0xdc292d2,0x0,0x106313e7,0x10019303,0x0,0x1590,0xf5713e5,0x414c79749d31356,0x2b52518c9df12ad,0x9e7ccbd1378,0x27ef,0x7a38e22949b,0x5bd8a791391,0x1e3132aa5a54ad813ce,0x975ceef9867,0x0,0x14de,0x33fc5cf49d39398,0x43a26f1cb3a941d,0xab49483,0x15d3,0x0,0xd4592f5,0x10439fae,0x205a3780656c9dd9390,0x3f5e57d0ac09484,0x1873,0x11b01abc,0x8af0cd41442,0x73d09ee1369,0x9c3936d,0xeda14da,0xac29512,0x12ff,0x1ce0,0x1ce737946e70d7a92c2,0x5ef09b692fa,0x1356,0xd6412a9]

private def pack49 : Array ℕ := #[0x0,0x276f2fc25690a94145d,0x15e5,0x1ea8,0x808cf699eb4,0x0,0x123c13cd,0x7240c361378,0x1cbb34866580aee1511,0x43288358cea14ad,0x113015fb,0x247f3f1c6330c3e17b1,0x13c4,0xf5f17bc,0x1a78,0x44ce75d8c7b1664,0xa4b1384,0x0,0x1860,0xa67945c,0x12a9,0xc6493c0,0x85410369970,0x4d8c95b9244,0x20a4,0x16ea,0x70f8bcb1758,0x6bb8a859428,0x7a30dd695a8,0x800ca6913c4,0x32d055f8a491394,0xbd2157c,0xb1c9390,0x0,0x90949df127a,0x7f58cbe9539,0x0,0x194f,0x0,0x601cbb29321,0xc939391,0x67c8af41354,0xd1b1784,0xa0dd15f9a68,0x876503a970f,0x24ab34905d7caea135e,0x10219b97,0x15e3,0xca896aa,0x22933060551ca1813bc,0x284b44825f90ad9926c,0x6bf4b3a1350,0x6474ab29492,0x1643,0x4c665730a9c939b,0x7204c72945c,0xd05134d,0xaa2142b,0x2f405e2cbab9605,0x109b1540,0x526c5fc8afc95c5,0xa41932c,0x5620ab993ed,0xf8f1806]

private def pack50 : Array ℕ := #[0x271e336e4f849d69316,0x126b,0x17e9,0x8d850b795ee2b1455a0aa8953c,0xcf39974,0x19d0,0x1705,0x21493eae61449b91350,0x6e88adc15b7,0x717cbdc1709,0x7688d511405,0x5a58a64942d,0x198a,0xd2397c7,0xdc518972e7c52bc9f0131f,0x2335,0xa038a1a12af,0xe3a95af,0xb3f9297,0xda2948e,0x25f63f2e553c9e81283,0x697495892a1,0x607cabc1539,0x6c40bbf9276,0x1337,0x16b9,0x0,0x63e0bf31567,0x1e16,0x159b2ad85350a6514a1,0x10d3197a,0x1359,0xc11179c,0x95e1249,0x1555,0x0,0x1584,0x0,0x9a1133d,0x138d,0x12ec,0x0,0x9254d2e144d,0x0,0x592ca9a137f,0x0,0xccd97b9,0x0,0xe31155d,0x241741606f08a1b133e,0x41c45a00a301395,0xa14ca629422,0x34946818bdb1345,0x1e98,0xf65137a,0x4c767f2ca771414,0x23ba,0xed91a0d,0x0,0x76ccd8612d6,0x1370,0x7118b6996b1,0x15c1,0x19c7]

private def pack51 : Array ℕ := #[0x14b1,0x337e5d98a9294bb,0xc1193a9,0xba49734,0xcd31445,0x34ce6944cef130d,0x163f,0x2a625470a4d127e,0x5ebca879316,0x7220cd395db,0x61b0b4f9427,0x0,0x1597,0xc94940f,0x942cf6599ec,0x1c32,0xec1956c,0x1438,0x1cb3,0x6868c2215a6,0x1b6b,0x11021220,0x7b84bb81625,0x11d3a0b4,0x0,0xe7c93b1,0x1cc92ab054dca8f940d,0xd1c955d,0x78c4bb8946f,0xf4c95b6,0x0,0xac41345,0x9cd1373,0x21d13902664ca0f939e,0x50766e84a1c9356,0x9240c259370,0x1b44,0x50406ed8bbd962c,0x7188be41563,0x89e0b1994c2,0xc961302,0x9820a0a12ec,0xad814b6,0xdff15ed,0x1c8c,0xcde18f1,0xbd09453,0xd029860305655e49ea92bf,0x1961,0x8358c7797a4,0x0,0x7314cc613f6,0x5d24a4093e8,0xf5f1746,0x8ddceed13e9,0x6ab4bf09500,0x356055d09af1264,0x114b9cfa385658cc9151215,0xd9f93df,0x139da0803ffc7610aa312e8,0xc4c16a5,0x1ae2,0x3ee4649caee1290,0xfe49e68]

private def pack52 : Array ℕ := #[0x1216208736c868c4a6a13b9,0x0,0x6540a6b93c4,0x0,0x8850f3795fc,0xf7a1a10,0x1ad1,0x1460,0x9f2139d,0xee61235,0x12a9,0x0,0x41968160a201251,0xdda140a,0xd8a1449,0x6e24d2b18a7,0xf599e40,0x1aa1,0x18fc,0x65c4aa89429,0x8f689d61329,0x9e010e296bf,0x1138977e,0x6f98c7c969a2c4e55ac9131211,0x1585,0x14a7,0x1566,0x19ce,0x320050849b6928c,0x152f,0x1408,0x0,0x121f96fa,0x11a19bb12cac583ca961317,0x82ccff4136f,0x92ace259ba9,0x0,0x1999,0x1e9b,0x11499a14,0xa12cd0c17052b405308a5e9445,0x9fa911d1684,0x796ca66924d,0x5ff0bea96c7,0x4c666224c4094ed,0x0,0x27ca38865b10a4c9495,0x3d2e5dc4a579453,0xd4714ed,0x0,0x14ac,0x71fcaac94d5,0x0,0x1acd2b7e54b8a381426,0x81fcf5299b7,0x2e9454d09f89328,0xfb49809,0xc5a97fb,0xf339c8d,0x0,0x7700ea89459,0x122a17aa,0xc96186730045314988929d,0x6128b551349]

private def pack53 : Array ℕ := #[0x52226ea0c52188f,0x44786964b271592,0x23fe2c9e5610a751407,0x19ba,0x137c968c2cee50f89d1935c,0x6428c2093e1,0x10f3155b,0x10559618,0x174d,0x1b9f36a265b4b79139d,0x0,0x7a4ca139400,0x208a,0x852cc9c9755,0xd3e97bf,0x6978c441370,0xf3918f9,0x7cccd0f15d6,0xb3d1312,0x225a319659c0ac1156c,0x111717e2,0x6dd8d6193be,0x20d0,0xb599659,0x171a2b2455ccab3940f,0x18ab,0x7ae0d51985a,0x0,0xa0fcae4934f,0x28eb,0x8018df2988b2c84576cad9159c,0x0,0x989d28c982e,0x9b4cbee169f,0x339a57c49cd1384,0x9e0939d,0x0,0x5710a969252,0x13d9,0x14d0,0x7adce681460,0x1a8230d45a8c9df1315,0x19ab,0x1a57,0xd5c19ac,0x1515,0xcdd14b9,0x7068d9b9509,0x51688040e7f1633,0x0,0xa5f94b1,0xd01191f,0x134e1ae6,0x8af4b6e9613,0x1acd2dc8571ca791299,0x128e,0x0,0x86b8d9314c5,0x8be505c98b5,0xb6794f1,0x6ea0d501332,0x0,0x34406340c589419,0x2c8251dca3a12d9]

private def pack54 : Array ℕ := #[0x3cea6640c4412d1,0x0,0xb5c1409,0x35a650a492f924e,0xe2e967d,0x79f0d9f998b,0x10059753,0x317660409d992e7,0x1465,0x285a38c86ff8c939773,0x80d0aa0153b,0xafc1398,0xfdf1457,0xcf313e7,0x1e1c,0x17be,0x0,0xa24cd1c9379,0x1aa1,0x1202193d,0x0,0xb019536,0xc44982f,0x48865ea4bb41725,0x41306e84ca2131d,0xba6131e,0x28d4,0x0,0xf40172c,0x2f6254d0a251359,0x135e147c,0xdf6934c,0x0,0xc4a1204,0xab99286,0x20b238866754ce49365,0xbaa1433,0x72f0b641465,0x0,0xf541a2b,0x6900c669594,0x5680a8214b0,0x134e,0xe4819e2,0x387c6330b5a93e9,0x103e9388,0x5600a93931a,0xba3938e,0x11a1a0fc38ce663ccc616b4,0x167e,0x1368,0x152f,0x24933fec7b90de89911,0x80d0d99976c,0x0,0x1cad,0x0,0x933cf0e191b,0xcb818a5,0xd4a96cb,0xe469234,0x7578db612f1,0xbac15c8,0x0]

private def pack55 : Array ℕ := #[0xa0a14031a75,0x3f326d18caa159e,0x13b0,0xba0944e,0x4c205e7cbc894af,0x0,0xac414bd,0x0,0xac39579,0x1d32,0x11c41370,0x1672,0xdca97ee,0xe20956b2a845464a8a144e,0x1994,0x145a,0x6098b5195d6,0x377462b4b3e1301,0x0,0xe809cec,0x160e,0x8074cd11464,0x604cbfd17b9,0x18b9,0x20b33ace5ec4b6e160d,0x0,0xad09230,0x12ed,0xf4d93f5,0x1470,0x23f2,0x0,0xe0513dd,0x1489,0x1711,0x23d2,0x8780d199459,0x1631,0xe9413f3,0x3dc2518ca0d1398,0x0,0x0,0x5b54b2f92ef,0x355a56fc9db124b,0xd6f967729c850849a9130e,0xb7e9411,0x52f4a239403,0x1895,0x36fc6ca8c63945f,0x33f26720c3b1657,0x102e1557,0xbd7940a,0x6598c961452,0x17b02cbc52b0a4b943f,0xf22133f,0x2006,0xa3293f2,0x94a127f,0xbf81512,0x83990019dee,0x0,0x0,0xbac92fa,0x9fe8a2713db]

private def pack56 : Array ℕ := #[0x1774,0x155f,0x7e64b059541,0xc571685,0x196b,0x0,0x13a2,0x5a58b279326,0x3ee07db0ba994d3,0x68a8b179610,0xe15177e,0x0,0x5f64b7512bb,0x7eb0b9d16dd282e4fe095c1241,0xc6a944d,0x1c01,0x18de,0x802cb249522,0x0,0xc3f97ed,0x6f94d6416c6,0x5750a1b1431,0xc1715ac,0xe8e95d5,0x339a65ecc5812a7,0x0,0x4fde9df11bda366,0x1b05,0x159e,0xf4698d8,0x42c68538a3912ab,0x8f84eab15b3,0xb2f93d5,0xe3a96c0,0x1419,0x8724d9f1a6f,0x6088b9f9303,0x1c18,0x1689,0x1357,0xb051527,0xa629402,0x0,0x142d20ad35a65b54b5d12ec,0x1cab,0x23a2,0x0,0x4c847a54c5d94bd,0xdbf1a9332aa5f5ca2b13c3,0x8628bd816a8,0x0,0x5bdcb141445,0x173d,0x1a7d2f025660a4813ca,0x6060b3e13d0,0xd6c94df,0x81cccb79424,0x6718c3294e5,0x1e2935085d1cab0942e,0x1c13,0xf2d9ab9,0x0,0x48c47044c36152f,0x3a5263c4afa140d]

private def pack57 : Array ℕ := #[0x5720ade14ce,0x134b,0x146a,0x5f24b21121b,0x9e8c9e313a4,0xabc1353,0x249b40f86b20d2a9643,0x15b1,0x1bd9,0xe429453,0x18b0307a50f0a1393a0,0x1437,0x19c131665b9ca849370,0x3ffc69b4c7897a9,0x1cc9,0x14a2,0x14cf,0xb6c92f6,0xd5893b9,0x1477,0xbfa9720,0x9f3d1139782,0x12fd,0xa3e93f6,0x72e8aee9508,0x19e5,0x27ae,0x14379d40,0x1c4e35606794bcb169f,0x1ea82c905698a319442,0xaab940e,0x998131b,0x1a36313055f8a439338,0xe4816572c705714a6a1217,0xe42933f,0x1630,0x4fe86b64c2c1396,0x1e6f30de5520a7412bc,0x3e5c6204b499453,0x1418,0x1640,0x38ae6250a5692d0,0x41e47458b34956c,0x8888c1b966d,0x0,0xb3e12ac,0x19d1,0xa569455,0xd3e1970,0x135e,0x32cc5ee4aff1357,0x0,0xc321758,0x240e,0x37425d389f313ce,0xf289ad0,0x9ac1329,0x0,0x1759,0xe1c98b8,0x10251dfb,0xabd13b7,0xaa092ff,0x2f3c56c0a191308]

private def pack58 : Array ℕ := #[0x1be3,0x355060c8bce9362,0x1849,0x17dd2d2656709cc121a,0x1432,0xc4813e2,0x474671b8d4397c2,0xda4147b,0x8b24c8498f4,0x0,0x862ce129a5632326254c3795aa,0x64c0af6141b,0xbd69548,0x72f4cb795b0,0x38565c04b3e91df,0xc619573,0xd669330,0x1aa5,0x114a1277,0xdc196ab,0xc5a92fa,0x1812,0x1d0b,0x7720da4996b,0x2758,0x0,0xad29532,0x6ec0c981406,0x28a12dba5860a4b1362,0x179e,0x63649c6931a,0x1b82,0x4d12817cfca182d,0x57dcac313ce,0x62d0b5c1305,0x147f,0x1e47,0x6a20c349786,0x10d814b0,0x0,0x396470fcc5213b7,0x61c0ab713d0,0xd0696fb,0x10a9979a2c7a58b8a5593c8,0x6f08d4d1a27,0x0,0xd4914e3,0x7cece5d13f8,0x45a27f04e771c0b33546528939923a,0x11c813a1,0x144e135e,0x0,0x12011cf6,0x137c,0x9a10b911464,0x1ba1,0xa5b1331,0x1573,0x88d0b2a935e,0xb8a136c,0xbe0129e,0x6dd0d30135b,0x1410143d,0xc1914fc]

private def pack59 : Array ℕ := #[0xd0414f5,0x9e812f2,0x1687,0x15fb,0x346259e4aac944d,0x1e8d,0xe09946f,0x13e3,0x6064a309341,0x38ea5fb4b6814cb,0x5e30bb51594,0x5828a1b1358,0x1786,0x5754a5c13db,0x6bd49be1236,0x294347ee8e10fc19f6e2ed85dac9f91288,0xc22157a,0x1525,0x38cc6a54acf1365,0x13959d6b3aac554c998927f,0x7fa4aaf93f0,0xac2930d,0xd27187d,0x0,0x1dd1,0x290e31e254fc9b692e7,0x1564,0x1625,0x0,0x9bd91c29aaf2db259f0b201609,0x91089fb134c,0xad0940d,0x8bf510d12c2,0x216d31665190a1413f1,0x11151faa,0x392467709d0130c,0x15aa,0x17862d365a18aaa13df,0x1d92,0x86c0d3d17c4,0xe389392,0xe99133c,0x35f259909c49377,0x5ff0bf3946f,0xd2c95ae,0xa0a90c19b1a,0x33e66384ae7130e,0x494e6bf0d189257,0x9598c311396,0x4c2466d0b55127b,0x1cb7,0x1819,0xc989832,0x1492,0x11111a9f321a60a8b4513db,0x18b4,0x0,0x23ab,0x1472,0xccb169c,0x2100,0xbf097c0,0x6b28c469823,0x16cb]

private def pack60 : Array ℕ := #[0x0,0x515c78b8ae494bb,0x1675,0xfce1793,0x0,0x4d2c59a4945124c,0x1592,0xb1f1630,0x0,0x9ea92f2,0x11eb938a,0xa0c12aa,0xdfb9832,0x1ae92dfc5ba4a2313f6,0xb249503,0x11db1a1a,0x91dd1779288,0xc2b153b,0x35605e58bb21431,0xb9a9650,0x0,0xb1f15da,0x34d86260abf125b,0x6fd0a239438,0x17152cb85438a6614bd,0x11fe13c2,0x31f259ccb0395e1,0xf1119dc,0x661ca2212f6,0xe79163b,0x16fc2dc2516ca1813c9,0x204f38145180a2712fa,0x5c94a1f93d4,0x9000c6f1423,0x6fc8a72133a,0x57649fb9248,0x140d,0x0,0x1c1b,0x297751285a049e0939f,0xd6f1a6b,0x0,0x680cc2e17fc,0x4ebe99f0a3493f6,0x34b25b60a079349,0x0,0xa0a8b221329,0xff59524,0xc2094c0,0x7d50e291a03,0x9848c1a9416,0x9a7930c,0x4ffa573ca9593a6,0x1ae334005facb3e15b1,0x10bb143a,0x0,0x97950171313,0x4fa251909cc12d4,0xfaf1e0f,0xfd59876,0xf0b19962c1a5820aa112aa,0x289c,0x6fdcaeb144d,0x3b267264b2f149d]

private def pack61 : Array ℕ := #[0x13f5,0x9a10ba295c1,0x65b4cb493be,0x7e10afe9285,0x10219627,0x2144,0x13cb978a,0xcd49836,0x49505e2c9691277,0xf961c64,0x1572,0x3410644cb0f1532,0x229039c66740c631573,0x11b0127c,0x0,0x1262931a,0x103d1acb2f705c4cb571359,0x171a,0xd4914c3,0xa709319,0xebc1d63,0x416c6e70a811435,0x555ca4612ab,0x6b58c1215bc,0xdb01b4b,0x777ceef1753,0x2ffe5a40a38933f,0x15e5,0x0,0x6f1cde31b8033e254eca56141d,0xaf39478,0x6d18b0a93cd,0xd1e133d,0x8984be517a8,0x0,0xd5f192e,0x236c,0x6aa8d2195b2,0x8a10d641273,0x3b3e6100c159383,0x10aa1a9d,0xdaf1892,0xc58157b,0x1b87306c58a0b09957b,0x3a9c6298a069363,0x0,0x0,0x0,0x5a38b0411f5,0xe0213c8,0xd719a70,0x121417a5,0xb3193f0,0xf6e9610,0xf1c9858,0x1871,0x1569,0x1726,0x1867,0xbef1480,0x126b,0x1317,0x593cb171339,0x0]

private def pack62 : Array ℕ := #[0x161a,0xb56938e,0x1411,0xf539bbc,0xc0f9736,0x44e286aca4a944c,0x0,0x391e69bccd214e5,0x38765b18b0393e9,0x12e4,0xe889339,0x0,0x688ca5713f9,0xaf0145d,0x14f9,0xc7895f5,0x12e0,0x0,0x3f1a5adcaa512e1,0x40945b649f113dd,0x142d,0x0,0x1d75,0x3c647334df514ed,0x15e4,0x0,0x9471267,0xbdd9313,0x2d0459ac9e6135b,0xc92972a,0x2150386c6e00bbd94d6,0x186c,0xc95979c,0x1aa6,0xf9c1a1e,0xfd11654,0x448281acda99713,0x245a,0x6ab4d2395ce,0x19b7,0xa36cf2992d1,0xb8f9321,0x5dccba8956f,0x2f3e5984a8a9432,0x136194bc,0xeab1bf2,0x13c198062b8a556c96e1283,0x630cb1d1449,0xacf12a4,0x0,0x2fca57c89e413ad,0x11e41361,0x12d3,0x0,0x691cd1b13da,0x10d817c5,0xdd2139b,0x143b9587,0x1300,0xe6e97912e3c4c7498412d4,0x0,0x1259936f,0x0,0x1ac5]

private def pack63 : Array ℕ := #[0xed01383,0x8a6cbff943a,0x98312f1,0x18e5,0x488e6e20cc89622,0x72a0ab214f1,0x154d,0x7250b6696ba2b7e4fcc9b612a1,0x35b25de4afe933d,0xd481a8b,0x1335,0xd3e14a2,0xa094d8797fc2d2e56d0a9e13e5,0xc39931d,0x46125710aa81344,0x2b1c5404a161414,0x4c1a5c20af21324,0x11c597c5,0x18fa,0x30d055289bb12e9,0xe2d1c57,0x85ccad6932d,0x0,0x6568bfd1650,0x6908b4692fc,0xde2151d,0xd2e1991,0xc209742,0x6400a3a9363,0x19ac,0xcc79844,0x1d23,0x1254,0x9cf9319,0x5abcb1e15bc,0x120b9489,0x0,0xda81745,0x6d70a4b9424,0x0,0x86cd090149a,0x64e0ba294d8,0x7338b759608,0x8048ec6967c,0x1f08,0x424e7120aba12c0,0x23d9,0xa8c1464,0x0,0x3e1e68c0acf1369,0xfca160d,0x16ef,0x11e818a1,0x15cc,0xbb893f5,0x1571,0x86e0b7b137d,0x1f37,0xf5594aa,0x11cf9750,0x6044b44965e,0x10581a54,0xe49986c2f8653a49cf9250,0x188a]

private def packAt (i : ℕ) : ℕ :=
  if i < 2048 then
    if i < 1024 then
      if i < 512 then
        if i < 256 then
          if i < 128 then
            if i < 64 then
              pack0[i%64]?.getD 0
            else
              pack1[i%64]?.getD 0
          else
            if i < 192 then
              pack2[i%64]?.getD 0
            else
              pack3[i%64]?.getD 0
        else
          if i < 384 then
            if i < 320 then
              pack4[i%64]?.getD 0
            else
              pack5[i%64]?.getD 0
          else
            if i < 448 then
              pack6[i%64]?.getD 0
            else
              pack7[i%64]?.getD 0
      else
        if i < 768 then
          if i < 640 then
            if i < 576 then
              pack8[i%64]?.getD 0
            else
              pack9[i%64]?.getD 0
          else
            if i < 704 then
              pack10[i%64]?.getD 0
            else
              pack11[i%64]?.getD 0
        else
          if i < 896 then
            if i < 832 then
              pack12[i%64]?.getD 0
            else
              pack13[i%64]?.getD 0
          else
            if i < 960 then
              pack14[i%64]?.getD 0
            else
              pack15[i%64]?.getD 0
    else
      if i < 1536 then
        if i < 1280 then
          if i < 1152 then
            if i < 1088 then
              pack16[i%64]?.getD 0
            else
              pack17[i%64]?.getD 0
          else
            if i < 1216 then
              pack18[i%64]?.getD 0
            else
              pack19[i%64]?.getD 0
        else
          if i < 1408 then
            if i < 1344 then
              pack20[i%64]?.getD 0
            else
              pack21[i%64]?.getD 0
          else
            if i < 1472 then
              pack22[i%64]?.getD 0
            else
              pack23[i%64]?.getD 0
      else
        if i < 1792 then
          if i < 1664 then
            if i < 1600 then
              pack24[i%64]?.getD 0
            else
              pack25[i%64]?.getD 0
          else
            if i < 1728 then
              pack26[i%64]?.getD 0
            else
              pack27[i%64]?.getD 0
        else
          if i < 1920 then
            if i < 1856 then
              pack28[i%64]?.getD 0
            else
              pack29[i%64]?.getD 0
          else
            if i < 1984 then
              pack30[i%64]?.getD 0
            else
              pack31[i%64]?.getD 0
  else
    if i < 3072 then
      if i < 2560 then
        if i < 2304 then
          if i < 2176 then
            if i < 2112 then
              pack32[i%64]?.getD 0
            else
              pack33[i%64]?.getD 0
          else
            if i < 2240 then
              pack34[i%64]?.getD 0
            else
              pack35[i%64]?.getD 0
        else
          if i < 2432 then
            if i < 2368 then
              pack36[i%64]?.getD 0
            else
              pack37[i%64]?.getD 0
          else
            if i < 2496 then
              pack38[i%64]?.getD 0
            else
              pack39[i%64]?.getD 0
      else
        if i < 2816 then
          if i < 2688 then
            if i < 2624 then
              pack40[i%64]?.getD 0
            else
              pack41[i%64]?.getD 0
          else
            if i < 2752 then
              pack42[i%64]?.getD 0
            else
              pack43[i%64]?.getD 0
        else
          if i < 2944 then
            if i < 2880 then
              pack44[i%64]?.getD 0
            else
              pack45[i%64]?.getD 0
          else
            if i < 3008 then
              pack46[i%64]?.getD 0
            else
              pack47[i%64]?.getD 0
    else
      if i < 3584 then
        if i < 3328 then
          if i < 3200 then
            if i < 3136 then
              pack48[i%64]?.getD 0
            else
              pack49[i%64]?.getD 0
          else
            if i < 3264 then
              pack50[i%64]?.getD 0
            else
              pack51[i%64]?.getD 0
        else
          if i < 3456 then
            if i < 3392 then
              pack52[i%64]?.getD 0
            else
              pack53[i%64]?.getD 0
          else
            if i < 3520 then
              pack54[i%64]?.getD 0
            else
              pack55[i%64]?.getD 0
      else
        if i < 3840 then
          if i < 3712 then
            if i < 3648 then
              pack56[i%64]?.getD 0
            else
              pack57[i%64]?.getD 0
          else
            if i < 3776 then
              pack58[i%64]?.getD 0
            else
              pack59[i%64]?.getD 0
        else
          if i < 3968 then
            if i < 3904 then
              pack60[i%64]?.getD 0
            else
              pack61[i%64]?.getD 0
          else
            if i < 4032 then
              pack62[i%64]?.getD 0
            else
              pack63[i%64]?.getD 0

private def containsQuot (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | fuel+1,v => if v=0 then false else if v % 32768 = needle then true else containsQuot needle fuel (v / 32768)

private def marked (d : ℕ) : Bool := containsQuot (d/4096+1) 10 (packAt (d%4096))

private def p51 : QueryBounds.Plan := []

private theorem safe51 : QueryBounds.valid p51=true := rfl

private def p50 : QueryBounds.Plan := (0,[0, 0, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000])::p51

private theorem safe50 : QueryBounds.valid p50=true := by
  simp only [p50,QueryBounds.valid,safe51,Bool.and_true]
  decide +kernel

private def p49 : QueryBounds.Plan := (2482181,[0, 0, 2482181, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000])::p50

private theorem safe49 : QueryBounds.valid p49=true := by
  simp only [p49,QueryBounds.valid,safe50,Bool.and_true]
  decide +kernel

private def p48 : QueryBounds.Plan := (2942989,[0, 0, 2482181, 5425170, 1000000000, 1000000000, 1000000000, 1000000000])::p49

private theorem safe48 : QueryBounds.valid p48=true := by
  simp only [p48,QueryBounds.valid,safe49,Bool.and_true]
  decide +kernel

private def p47 : QueryBounds.Plan := (4257627,[0, 0, 2482181, 5425170, 9682797, 1000000000, 1000000000, 1000000000])::p48

private theorem safe47 : QueryBounds.valid p47=true := by
  simp only [p47,QueryBounds.valid,safe48,Bool.and_true]
  decide +kernel

private def p46 : QueryBounds.Plan := (5079448,[0, 0, 2482181, 5425170, 9682797, 14762245, 1000000000, 1000000000])::p47

private theorem safe46 : QueryBounds.valid p46=true := by
  simp only [p46,QueryBounds.valid,safe47,Bool.and_true]
  decide +kernel

private def p45 : QueryBounds.Plan := (5474534,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 1000000000])::p46

private theorem safe45 : QueryBounds.valid p45=true := by
  simp only [p45,QueryBounds.valid,safe46,Bool.and_true]
  decide +kernel

private def p44 : QueryBounds.Plan := (6233969,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p45

private theorem safe44 : QueryBounds.valid p44=true := by
  simp only [p44,QueryBounds.valid,safe45,Bool.and_true]
  decide +kernel

private def p43 : QueryBounds.Plan := (8279194,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p44

private theorem safe43 : QueryBounds.valid p43=true := by
  simp only [p43,QueryBounds.valid,safe44,Bool.and_true]
  decide +kernel

private def p42 : QueryBounds.Plan := (10003695,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p43

private theorem safe42 : QueryBounds.valid p42=true := by
  simp only [p42,QueryBounds.valid,safe43,Bool.and_true]
  decide +kernel

private def p41 : QueryBounds.Plan := (10262448,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p42

private theorem safe41 : QueryBounds.valid p41=true := by
  simp only [p41,QueryBounds.valid,safe42,Bool.and_true]
  decide +kernel

private def p40 : QueryBounds.Plan := (10756825,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p41

private theorem safe40 : QueryBounds.valid p40=true := by
  simp only [p40,QueryBounds.valid,safe41,Bool.and_true]
  decide +kernel

private def p39 : QueryBounds.Plan := (10992761,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p40

private theorem safe39 : QueryBounds.valid p39=true := by
  simp only [p39,QueryBounds.valid,safe40,Bool.and_true]
  decide +kernel

private def p38 : QueryBounds.Plan := (12066012,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p39

private theorem safe38 : QueryBounds.valid p38=true := by
  simp only [p38,QueryBounds.valid,safe39,Bool.and_true]
  decide +kernel

private def p37 : QueryBounds.Plan := (12260418,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p38

private theorem safe37 : QueryBounds.valid p37=true := by
  simp only [p37,QueryBounds.valid,safe38,Bool.and_true]
  decide +kernel

private def p36 : QueryBounds.Plan := (12805754,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p37

private theorem safe36 : QueryBounds.valid p36=true := by
  simp only [p36,QueryBounds.valid,safe37,Bool.and_true]
  decide +kernel

private def p35 : QueryBounds.Plan := (13297207,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p36

private theorem safe35 : QueryBounds.valid p35=true := by
  simp only [p35,QueryBounds.valid,safe36,Bool.and_true]
  decide +kernel

private def p34 : QueryBounds.Plan := (13596726,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p35

private theorem safe34 : QueryBounds.valid p34=true := by
  simp only [p34,QueryBounds.valid,safe35,Bool.and_true]
  decide +kernel

private def p33 : QueryBounds.Plan := (14006470,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p34

private theorem safe33 : QueryBounds.valid p33=true := by
  simp only [p33,QueryBounds.valid,safe34,Bool.and_true]
  decide +kernel

private def p32 : QueryBounds.Plan := (14371835,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p33

private theorem safe32 : QueryBounds.valid p32=true := by
  simp only [p32,QueryBounds.valid,safe33,Bool.and_true]
  decide +kernel

private def p31 : QueryBounds.Plan := (14484340,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p32

private theorem safe31 : QueryBounds.valid p31=true := by
  simp only [p31,QueryBounds.valid,safe32,Bool.and_true]
  decide +kernel

private def p30 : QueryBounds.Plan := (14982604,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p31

private theorem safe30 : QueryBounds.valid p30=true := by
  simp only [p30,QueryBounds.valid,safe31,Bool.and_true]
  decide +kernel

private def p29 : QueryBounds.Plan := (15070211,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p30

private theorem safe29 : QueryBounds.valid p29=true := by
  simp only [p29,QueryBounds.valid,safe30,Bool.and_true]
  decide +kernel

private def p28 : QueryBounds.Plan := (15310942,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p29

private theorem safe28 : QueryBounds.valid p28=true := by
  simp only [p28,QueryBounds.valid,safe29,Bool.and_true]
  decide +kernel

private def p27 : QueryBounds.Plan := (15454089,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p28

private theorem safe27 : QueryBounds.valid p27=true := by
  simp only [p27,QueryBounds.valid,safe28,Bool.and_true]
  decide +kernel

private def p26 : QueryBounds.Plan := (15858661,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p27

private theorem safe26 : QueryBounds.valid p26=true := by
  simp only [p26,QueryBounds.valid,safe27,Bool.and_true]
  decide +kernel

private def p25 : QueryBounds.Plan := (15949866,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p26

private theorem safe25 : QueryBounds.valid p25=true := by
  simp only [p25,QueryBounds.valid,safe26,Bool.and_true]
  decide +kernel

private def p24 : QueryBounds.Plan := (15991860,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p25

private theorem safe24 : QueryBounds.valid p24=true := by
  simp only [p24,QueryBounds.valid,safe25,Bool.and_true]
  decide +kernel

private def p23 : QueryBounds.Plan := (16069063,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p24

private theorem safe23 : QueryBounds.valid p23=true := by
  simp only [p23,QueryBounds.valid,safe24,Bool.and_true]
  decide +kernel

private def p22 : QueryBounds.Plan := (16104440,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p23

private theorem safe22 : QueryBounds.valid p22=true := by
  simp only [p22,QueryBounds.valid,safe23,Bool.and_true]
  decide +kernel

private def p21 : QueryBounds.Plan := (16169153,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p22

private theorem safe21 : QueryBounds.valid p21=true := by
  simp only [p21,QueryBounds.valid,safe22,Bool.and_true]
  decide +kernel

private def p20 : QueryBounds.Plan := (16276599,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p21

private theorem safe20 : QueryBounds.valid p20=true := by
  simp only [p20,QueryBounds.valid,safe21,Bool.and_true]
  decide +kernel

private def p19 : QueryBounds.Plan := (16340282,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p20

private theorem safe19 : QueryBounds.valid p19=true := by
  simp only [p19,QueryBounds.valid,safe20,Bool.and_true]
  decide +kernel

private def p18 : QueryBounds.Plan := (16375733,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p19

private theorem safe18 : QueryBounds.valid p18=true := by
  simp only [p18,QueryBounds.valid,safe19,Bool.and_true]
  decide +kernel

private def p17 : QueryBounds.Plan := (16419699,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p18

private theorem safe17 : QueryBounds.valid p17=true := by
  simp only [p17,QueryBounds.valid,safe18,Bool.and_true]
  decide +kernel

private def p16 : QueryBounds.Plan := (16432143,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p17

private theorem safe16 : QueryBounds.valid p16=true := by
  simp only [p16,QueryBounds.valid,safe17,Bool.and_true]
  decide +kernel

private def p15 : QueryBounds.Plan := (16454062,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p16

private theorem safe15 : QueryBounds.valid p15=true := by
  simp only [p15,QueryBounds.valid,safe16,Bool.and_true]
  decide +kernel

private def p14 : QueryBounds.Plan := (16480334,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p15

private theorem safe14 : QueryBounds.valid p14=true := by
  simp only [p14,QueryBounds.valid,safe15,Bool.and_true]
  decide +kernel

private def p13 : QueryBounds.Plan := (16487536,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p14

private theorem safe13 : QueryBounds.valid p13=true := by
  simp only [p13,QueryBounds.valid,safe14,Bool.and_true]
  decide +kernel

private def p12 : QueryBounds.Plan := (16505148,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p13

private theorem safe12 : QueryBounds.valid p12=true := by
  simp only [p12,QueryBounds.valid,safe13,Bool.and_true]
  decide +kernel

private def p11 : QueryBounds.Plan := (16517693,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p12

private theorem safe11 : QueryBounds.valid p11=true := by
  simp only [p11,QueryBounds.valid,safe12,Bool.and_true]
  decide +kernel

private def p10 : QueryBounds.Plan := (16523780,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p11

private theorem safe10 : QueryBounds.valid p10=true := by
  simp only [p10,QueryBounds.valid,safe11,Bool.and_true]
  decide +kernel

private def p9 : QueryBounds.Plan := (16526251,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p10

private theorem safe9 : QueryBounds.valid p9=true := by
  simp only [p9,QueryBounds.valid,safe10,Bool.and_true]
  decide +kernel

private def p8 : QueryBounds.Plan := (16530216,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p9

private theorem safe8 : QueryBounds.valid p8=true := by
  simp only [p8,QueryBounds.valid,safe9,Bool.and_true]
  decide +kernel

private def p7 : QueryBounds.Plan := (16534177,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p8

private theorem safe7 : QueryBounds.valid p7=true := by
  simp only [p7,QueryBounds.valid,safe8,Bool.and_true]
  decide +kernel

private def p6 : QueryBounds.Plan := (16535078,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p7

private theorem safe6 : QueryBounds.valid p6=true := by
  simp only [p6,QueryBounds.valid,safe7,Bool.and_true]
  decide +kernel

private def p5 : QueryBounds.Plan := (16536859,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p6

private theorem safe5 : QueryBounds.valid p5=true := by
  simp only [p5,QueryBounds.valid,safe6,Bool.and_true]
  decide +kernel

private def p4 : QueryBounds.Plan := (16537482,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p5

private theorem safe4 : QueryBounds.valid p4=true := by
  simp only [p4,QueryBounds.valid,safe5,Bool.and_true]
  decide +kernel

private def p3 : QueryBounds.Plan := (16537677,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p4

private theorem safe3 : QueryBounds.valid p3=true := by
  simp only [p3,QueryBounds.valid,safe4,Bool.and_true]
  decide +kernel

private def p2 : QueryBounds.Plan := (16537906,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p3

private theorem safe2 : QueryBounds.valid p2=true := by
  simp only [p2,QueryBounds.valid,safe3,Bool.and_true]
  decide +kernel

private def p1 : QueryBounds.Plan := (16537964,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p2

private theorem safe1 : QueryBounds.valid p1=true := by
  simp only [p1,QueryBounds.valid,safe2,Bool.and_true]
  decide +kernel

private def p0 : QueryBounds.Plan := (16538015,[0, 0, 2482181, 5425170, 9682797, 14762245, 20236779, 26470748])::p1

private theorem safe0 : QueryBounds.valid p0=true := by
  simp only [p0,QueryBounds.valid,safe1,Bool.and_true]
  decide +kernel

private theorem extend (w k : ℕ) (bs : List ℕ) (tail : QueryBounds.Plan)
    (legal : QueryBounds.valid tail=true)
    (skip : ∀ x ∈ sums (tail.map Prod.fst) (k+1), x≤rowCap → marked x=false)
    (hk : k≤7)
    (take : (QueryBounds.values tail k (rowCap-w)).all (fun x => !(marked (x+w)))=true) :
    ∀ x ∈ sums (((w,bs)::tail).map Prod.fst) (k+1), x≤rowCap → marked x=false := by
  intro x hx bound
  simp only [List.map_cons,sums,List.mem_append,List.mem_map] at hx
  rcases hx with old|⟨v,hv,rfl⟩
  · exact skip x old bound
  · have member := QueryBounds.covers tail legal k hk (rowCap-w) v (by omega) hv
    have absent := List.all_eq_true.mp take v member
    simpa using absent

private theorem negative51 : ∀ x ∈ sums (p51.map Prod.fst) 6, x≤rowCap → marked x=false := by simp [p51,sums]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take50 : (QueryBounds.values p51 5 (rowCap-0)).all (fun x => !(marked (x+0)))=true := by decide +kernel

private theorem negative50 : ∀ x ∈ sums (p50.map Prod.fst) 6, x≤rowCap → marked x=false := extend 0 5 ((p50.head!).2) p51 safe51 negative51 (by decide) take50

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take49 : (QueryBounds.values p50 5 (rowCap-2482181)).all (fun x => !(marked (x+2482181)))=true := by decide +kernel

private theorem negative49 : ∀ x ∈ sums (p49.map Prod.fst) 6, x≤rowCap → marked x=false := extend 2482181 5 ((p49.head!).2) p50 safe50 negative50 (by decide) take49

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take48 : (QueryBounds.values p49 5 (rowCap-2942989)).all (fun x => !(marked (x+2942989)))=true := by decide +kernel

private theorem negative48 : ∀ x ∈ sums (p48.map Prod.fst) 6, x≤rowCap → marked x=false := extend 2942989 5 ((p48.head!).2) p49 safe49 negative49 (by decide) take48

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take47 : (QueryBounds.values p48 5 (rowCap-4257627)).all (fun x => !(marked (x+4257627)))=true := by decide +kernel

private theorem negative47 : ∀ x ∈ sums (p47.map Prod.fst) 6, x≤rowCap → marked x=false := extend 4257627 5 ((p47.head!).2) p48 safe48 negative48 (by decide) take47

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take46 : (QueryBounds.values p47 5 (rowCap-5079448)).all (fun x => !(marked (x+5079448)))=true := by decide +kernel

private theorem negative46 : ∀ x ∈ sums (p46.map Prod.fst) 6, x≤rowCap → marked x=false := extend 5079448 5 ((p46.head!).2) p47 safe47 negative47 (by decide) take46

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take45 : (QueryBounds.values p46 5 (rowCap-5474534)).all (fun x => !(marked (x+5474534)))=true := by decide +kernel

private theorem negative45 : ∀ x ∈ sums (p45.map Prod.fst) 6, x≤rowCap → marked x=false := extend 5474534 5 ((p45.head!).2) p46 safe46 negative46 (by decide) take45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take44 : (QueryBounds.values p45 5 (rowCap-6233969)).all (fun x => !(marked (x+6233969)))=true := by decide +kernel

private theorem negative44 : ∀ x ∈ sums (p44.map Prod.fst) 6, x≤rowCap → marked x=false := extend 6233969 5 ((p44.head!).2) p45 safe45 negative45 (by decide) take44

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take43 : (QueryBounds.values p44 5 (rowCap-8279194)).all (fun x => !(marked (x+8279194)))=true := by decide +kernel

private theorem negative43 : ∀ x ∈ sums (p43.map Prod.fst) 6, x≤rowCap → marked x=false := extend 8279194 5 ((p43.head!).2) p44 safe44 negative44 (by decide) take43

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take42 : (QueryBounds.values p43 5 (rowCap-10003695)).all (fun x => !(marked (x+10003695)))=true := by decide +kernel

private theorem negative42 : ∀ x ∈ sums (p42.map Prod.fst) 6, x≤rowCap → marked x=false := extend 10003695 5 ((p42.head!).2) p43 safe43 negative43 (by decide) take42

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take41 : (QueryBounds.values p42 5 (rowCap-10262448)).all (fun x => !(marked (x+10262448)))=true := by decide +kernel

private theorem negative41 : ∀ x ∈ sums (p41.map Prod.fst) 6, x≤rowCap → marked x=false := extend 10262448 5 ((p41.head!).2) p42 safe42 negative42 (by decide) take41

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take40 : (QueryBounds.values p41 5 (rowCap-10756825)).all (fun x => !(marked (x+10756825)))=true := by decide +kernel

private theorem negative40 : ∀ x ∈ sums (p40.map Prod.fst) 6, x≤rowCap → marked x=false := extend 10756825 5 ((p40.head!).2) p41 safe41 negative41 (by decide) take40

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take39 : (QueryBounds.values p40 5 (rowCap-10992761)).all (fun x => !(marked (x+10992761)))=true := by decide +kernel

private theorem negative39 : ∀ x ∈ sums (p39.map Prod.fst) 6, x≤rowCap → marked x=false := extend 10992761 5 ((p39.head!).2) p40 safe40 negative40 (by decide) take39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take38 : (QueryBounds.values p39 5 (rowCap-12066012)).all (fun x => !(marked (x+12066012)))=true := by decide +kernel

private theorem negative38 : ∀ x ∈ sums (p38.map Prod.fst) 6, x≤rowCap → marked x=false := extend 12066012 5 ((p38.head!).2) p39 safe39 negative39 (by decide) take38

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take37 : (QueryBounds.values p38 5 (rowCap-12260418)).all (fun x => !(marked (x+12260418)))=true := by decide +kernel

private theorem negative37 : ∀ x ∈ sums (p37.map Prod.fst) 6, x≤rowCap → marked x=false := extend 12260418 5 ((p37.head!).2) p38 safe38 negative38 (by decide) take37

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take36 : (QueryBounds.values p37 5 (rowCap-12805754)).all (fun x => !(marked (x+12805754)))=true := by decide +kernel

private theorem negative36 : ∀ x ∈ sums (p36.map Prod.fst) 6, x≤rowCap → marked x=false := extend 12805754 5 ((p36.head!).2) p37 safe37 negative37 (by decide) take36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take35 : (QueryBounds.values p36 5 (rowCap-13297207)).all (fun x => !(marked (x+13297207)))=true := by decide +kernel

private theorem negative35 : ∀ x ∈ sums (p35.map Prod.fst) 6, x≤rowCap → marked x=false := extend 13297207 5 ((p35.head!).2) p36 safe36 negative36 (by decide) take35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take34 : (QueryBounds.values p35 5 (rowCap-13596726)).all (fun x => !(marked (x+13596726)))=true := by decide +kernel

private theorem negative34 : ∀ x ∈ sums (p34.map Prod.fst) 6, x≤rowCap → marked x=false := extend 13596726 5 ((p34.head!).2) p35 safe35 negative35 (by decide) take34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take33 : (QueryBounds.values p34 5 (rowCap-14006470)).all (fun x => !(marked (x+14006470)))=true := by decide +kernel

private theorem negative33 : ∀ x ∈ sums (p33.map Prod.fst) 6, x≤rowCap → marked x=false := extend 14006470 5 ((p33.head!).2) p34 safe34 negative34 (by decide) take33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take32 : (QueryBounds.values p33 5 (rowCap-14371835)).all (fun x => !(marked (x+14371835)))=true := by decide +kernel

private theorem negative32 : ∀ x ∈ sums (p32.map Prod.fst) 6, x≤rowCap → marked x=false := extend 14371835 5 ((p32.head!).2) p33 safe33 negative33 (by decide) take32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take31 : (QueryBounds.values p32 5 (rowCap-14484340)).all (fun x => !(marked (x+14484340)))=true := by decide +kernel

private theorem negative31 : ∀ x ∈ sums (p31.map Prod.fst) 6, x≤rowCap → marked x=false := extend 14484340 5 ((p31.head!).2) p32 safe32 negative32 (by decide) take31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take30 : (QueryBounds.values p31 5 (rowCap-14982604)).all (fun x => !(marked (x+14982604)))=true := by decide +kernel

private theorem negative30 : ∀ x ∈ sums (p30.map Prod.fst) 6, x≤rowCap → marked x=false := extend 14982604 5 ((p30.head!).2) p31 safe31 negative31 (by decide) take30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take29 : (QueryBounds.values p30 5 (rowCap-15070211)).all (fun x => !(marked (x+15070211)))=true := by decide +kernel

private theorem negative29 : ∀ x ∈ sums (p29.map Prod.fst) 6, x≤rowCap → marked x=false := extend 15070211 5 ((p29.head!).2) p30 safe30 negative30 (by decide) take29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take28 : (QueryBounds.values p29 5 (rowCap-15310942)).all (fun x => !(marked (x+15310942)))=true := by decide +kernel

private theorem negative28 : ∀ x ∈ sums (p28.map Prod.fst) 6, x≤rowCap → marked x=false := extend 15310942 5 ((p28.head!).2) p29 safe29 negative29 (by decide) take28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take27 : (QueryBounds.values p28 5 (rowCap-15454089)).all (fun x => !(marked (x+15454089)))=true := by decide +kernel

private theorem negative27 : ∀ x ∈ sums (p27.map Prod.fst) 6, x≤rowCap → marked x=false := extend 15454089 5 ((p27.head!).2) p28 safe28 negative28 (by decide) take27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take26 : (QueryBounds.values p27 5 (rowCap-15858661)).all (fun x => !(marked (x+15858661)))=true := by decide +kernel

private theorem negative26 : ∀ x ∈ sums (p26.map Prod.fst) 6, x≤rowCap → marked x=false := extend 15858661 5 ((p26.head!).2) p27 safe27 negative27 (by decide) take26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take25 : (QueryBounds.values p26 5 (rowCap-15949866)).all (fun x => !(marked (x+15949866)))=true := by decide +kernel

private theorem negative25 : ∀ x ∈ sums (p25.map Prod.fst) 6, x≤rowCap → marked x=false := extend 15949866 5 ((p25.head!).2) p26 safe26 negative26 (by decide) take25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take24 : (QueryBounds.values p25 5 (rowCap-15991860)).all (fun x => !(marked (x+15991860)))=true := by decide +kernel

private theorem negative24 : ∀ x ∈ sums (p24.map Prod.fst) 6, x≤rowCap → marked x=false := extend 15991860 5 ((p24.head!).2) p25 safe25 negative25 (by decide) take24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take23 : (QueryBounds.values p24 5 (rowCap-16069063)).all (fun x => !(marked (x+16069063)))=true := by decide +kernel

private theorem negative23 : ∀ x ∈ sums (p23.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16069063 5 ((p23.head!).2) p24 safe24 negative24 (by decide) take23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take22 : (QueryBounds.values p23 5 (rowCap-16104440)).all (fun x => !(marked (x+16104440)))=true := by decide +kernel

private theorem negative22 : ∀ x ∈ sums (p22.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16104440 5 ((p22.head!).2) p23 safe23 negative23 (by decide) take22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take21 : (QueryBounds.values p22 5 (rowCap-16169153)).all (fun x => !(marked (x+16169153)))=true := by decide +kernel

private theorem negative21 : ∀ x ∈ sums (p21.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16169153 5 ((p21.head!).2) p22 safe22 negative22 (by decide) take21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take20 : (QueryBounds.values p21 5 (rowCap-16276599)).all (fun x => !(marked (x+16276599)))=true := by decide +kernel

private theorem negative20 : ∀ x ∈ sums (p20.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16276599 5 ((p20.head!).2) p21 safe21 negative21 (by decide) take20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take19 : (QueryBounds.values p20 5 (rowCap-16340282)).all (fun x => !(marked (x+16340282)))=true := by decide +kernel

private theorem negative19 : ∀ x ∈ sums (p19.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16340282 5 ((p19.head!).2) p20 safe20 negative20 (by decide) take19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take18 : (QueryBounds.values p19 5 (rowCap-16375733)).all (fun x => !(marked (x+16375733)))=true := by decide +kernel

private theorem negative18 : ∀ x ∈ sums (p18.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16375733 5 ((p18.head!).2) p19 safe19 negative19 (by decide) take18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take17 : (QueryBounds.values p18 5 (rowCap-16419699)).all (fun x => !(marked (x+16419699)))=true := by decide +kernel

private theorem negative17 : ∀ x ∈ sums (p17.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16419699 5 ((p17.head!).2) p18 safe18 negative18 (by decide) take17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take16 : (QueryBounds.values p17 5 (rowCap-16432143)).all (fun x => !(marked (x+16432143)))=true := by decide +kernel

private theorem negative16 : ∀ x ∈ sums (p16.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16432143 5 ((p16.head!).2) p17 safe17 negative17 (by decide) take16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take15 : (QueryBounds.values p16 5 (rowCap-16454062)).all (fun x => !(marked (x+16454062)))=true := by decide +kernel

private theorem negative15 : ∀ x ∈ sums (p15.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16454062 5 ((p15.head!).2) p16 safe16 negative16 (by decide) take15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take14 : (QueryBounds.values p15 5 (rowCap-16480334)).all (fun x => !(marked (x+16480334)))=true := by decide +kernel

private theorem negative14 : ∀ x ∈ sums (p14.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16480334 5 ((p14.head!).2) p15 safe15 negative15 (by decide) take14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take13 : (QueryBounds.values p14 5 (rowCap-16487536)).all (fun x => !(marked (x+16487536)))=true := by decide +kernel

private theorem negative13 : ∀ x ∈ sums (p13.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16487536 5 ((p13.head!).2) p14 safe14 negative14 (by decide) take13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take12 : (QueryBounds.values p13 5 (rowCap-16505148)).all (fun x => !(marked (x+16505148)))=true := by decide +kernel

private theorem negative12 : ∀ x ∈ sums (p12.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16505148 5 ((p12.head!).2) p13 safe13 negative13 (by decide) take12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take11 : (QueryBounds.values p12 5 (rowCap-16517693)).all (fun x => !(marked (x+16517693)))=true := by decide +kernel

private theorem negative11 : ∀ x ∈ sums (p11.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16517693 5 ((p11.head!).2) p12 safe12 negative12 (by decide) take11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take10 : (QueryBounds.values p11 5 (rowCap-16523780)).all (fun x => !(marked (x+16523780)))=true := by decide +kernel

private theorem negative10 : ∀ x ∈ sums (p10.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16523780 5 ((p10.head!).2) p11 safe11 negative11 (by decide) take10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take9 : (QueryBounds.values p10 5 (rowCap-16526251)).all (fun x => !(marked (x+16526251)))=true := by decide +kernel

private theorem negative9 : ∀ x ∈ sums (p9.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16526251 5 ((p9.head!).2) p10 safe10 negative10 (by decide) take9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take8 : (QueryBounds.values p9 5 (rowCap-16530216)).all (fun x => !(marked (x+16530216)))=true := by decide +kernel

private theorem negative8 : ∀ x ∈ sums (p8.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16530216 5 ((p8.head!).2) p9 safe9 negative9 (by decide) take8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take7 : (QueryBounds.values p8 5 (rowCap-16534177)).all (fun x => !(marked (x+16534177)))=true := by decide +kernel

private theorem negative7 : ∀ x ∈ sums (p7.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16534177 5 ((p7.head!).2) p8 safe8 negative8 (by decide) take7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take6 : (QueryBounds.values p7 5 (rowCap-16535078)).all (fun x => !(marked (x+16535078)))=true := by decide +kernel

private theorem negative6 : ∀ x ∈ sums (p6.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16535078 5 ((p6.head!).2) p7 safe7 negative7 (by decide) take6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take5 : (QueryBounds.values p6 5 (rowCap-16536859)).all (fun x => !(marked (x+16536859)))=true := by decide +kernel

private theorem negative5 : ∀ x ∈ sums (p5.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16536859 5 ((p5.head!).2) p6 safe6 negative6 (by decide) take5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take4 : (QueryBounds.values p5 5 (rowCap-16537482)).all (fun x => !(marked (x+16537482)))=true := by decide +kernel

private theorem negative4 : ∀ x ∈ sums (p4.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16537482 5 ((p4.head!).2) p5 safe5 negative5 (by decide) take4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take3 : (QueryBounds.values p4 5 (rowCap-16537677)).all (fun x => !(marked (x+16537677)))=true := by decide +kernel

private theorem negative3 : ∀ x ∈ sums (p3.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16537677 5 ((p3.head!).2) p4 safe4 negative4 (by decide) take3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take2 : (QueryBounds.values p3 5 (rowCap-16537906)).all (fun x => !(marked (x+16537906)))=true := by decide +kernel

private theorem negative2 : ∀ x ∈ sums (p2.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16537906 5 ((p2.head!).2) p3 safe3 negative3 (by decide) take2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take1 : (QueryBounds.values p2 5 (rowCap-16537964)).all (fun x => !(marked (x+16537964)))=true := by decide +kernel

private theorem negative1 : ∀ x ∈ sums (p1.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16537964 5 ((p1.head!).2) p2 safe2 negative2 (by decide) take1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem take0 : (QueryBounds.values p1 5 (rowCap-16538015)).all (fun x => !(marked (x+16538015)))=true := by decide +kernel

private theorem negative0 : ∀ x ∈ sums (p0.map Prod.fst) 6, x≤rowCap → marked x=false := extend 16538015 5 ((p0.head!).2) p1 safe1 negative1 (by decide) take0

private def upperSums : List ℕ := [53005902, 51123553, 56770874, 50467444, 56680536, 54713545, 48410115, 56245007, 55232619, 53265628, 46962198, 55497472, 54485084, 52518093, 46214663, 42232151, 55669149, 49365719, 55013040, 48709610, 55935090, 54922702, 52955711, 46652281, 55490306, 56570982, 54487173, 53474785, 51507794, 45204364, 55823447, 53739638, 52727250, 50760259, 44456829, 40474317, 56110070, 55097682, 53130691, 46827261, 55803409, 55055874, 56136550, 54052741, 53040353, 51073362, 44769932, 56587336, 55574948, 53607957, 54688633, 52604824, 51592436, 49625445, 43322015, 53941098, 51857289, 50844901, 48877910, 42574480, 38591968, 55147300, 56366756, 54399765, 55480441, 53396632, 52384244, 50417253, 44113823, 55931227, 54918839, 52951848, 54032524, 51948715, 50936327, 48969336, 42665906, 53284989, 51201180, 50188792, 48221801, 41918371, 37935859, 55957707, 53873898, 52861510, 50894519, 51975195, 49891386, 48878998, 46912007, 40608577, 51227660, 49143851, 48131463, 46164472, 39861042, 35878530, 49779743, 47695934, 46683546, 44716555, 38413125, 34430613, 33683078]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 56925123 := by decide +kernel

private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u) || marked (q-156659319-u))

private def pts0 : List ℕ := [232169023, 232174938, 232187518]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear0 : pts0.all clearQ=true := by decide +kernel

private def pts1 : List ℕ := [232189910, 232214816, 232225287]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear1 : pts1.all clearQ=true := by decide +kernel

private def pts2 : List ℕ := [232272945, 232275926, 232317081]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear2 : pts2.all clearQ=true := by decide +kernel

private def pts3 : List ℕ := [232320338, 232341901, 232343691]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear3 : pts3.all clearQ=true := by decide +kernel

private def pts4 : List ℕ := [232344484, 232359677, 232415714]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear4 : pts4.all clearQ=true := by decide +kernel

private def pts5 : List ℕ := [232435689, 232436937, 232437275]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear5 : pts5.all clearQ=true := by decide +kernel

private def pts6 : List ℕ := [232438093, 232439874, 232448701]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear6 : pts6.all clearQ=true := by decide +kernel

private def pts7 : List ℕ := [232457194, 232457259, 232469804]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear7 : pts7.all clearQ=true := by decide +kernel

private def pts8 : List ℕ := [232491814, 232507937, 232520890]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear8 : pts8.all clearQ=true := by decide +kernel

private def pts9 : List ℕ := [232542809, 232570302, 232591727]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear9 : pts9.all clearQ=true := by decide +kernel

private def pts10 : List ℕ := [232591909, 232602706, 232624560]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear10 : pts10.all clearQ=true := by decide +kernel

private def pts11 : List ℕ := [232634670, 232651600, 232653608]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear11 : pts11.all clearQ=true := by decide +kernel

private def pts12 : List ℕ := [232693723, 232696678, 232712463]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear12 : pts12.all clearQ=true := by decide +kernel

private def pts13 : List ℕ := [232811066, 232812286, 232831841]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear13 : pts13.all clearQ=true := by decide +kernel

private def pts14 : List ℕ := [232840261, 232891428, 232924079]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear14 : pts14.all clearQ=true := by decide +kernel

private def pts15 : List ℕ := [232924218, 232942133, 232944537]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear15 : pts15.all clearQ=true := by decide +kernel

private def pts16 : List ℕ := [232945438, 232953364, 232962854]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear16 : pts16.all clearQ=true := by decide +kernel

private def pts17 : List ℕ := [232983408, 232997886, 233000636]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear17 : pts17.all clearQ=true := by decide +kernel

private def pts18 : List ℕ := [233007883, 233022061, 233027673]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear18 : pts18.all clearQ=true := by decide +kernel

private def pts19 : List ℕ := [233056972, 233091226, 233150649]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear19 : pts19.all clearQ=true := by decide +kernel

private def pts20 : List ℕ := [233153175, 233163722, 233164537]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear20 : pts20.all clearQ=true := by decide +kernel

private def pts21 : List ℕ := [233182373, 233191203, 233203016]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear21 : pts21.all clearQ=true := by decide +kernel

private def pts22 : List ℕ := [233247322, 233257335, 233273838]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear22 : pts22.all clearQ=true := by decide +kernel

private def pts23 : List ℕ := [233311746, 233340423, 233391062]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear23 : pts23.all clearQ=true := by decide +kernel

private def pts24 : List ℕ := [233400981, 233402941, 233410207]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear24 : pts24.all clearQ=true := by decide +kernel

private def pts25 : List ℕ := [233436728, 233459039, 233487207]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear25 : pts25.all clearQ=true := by decide +kernel

private def pts26 : List ℕ := [233494218, 233508280, 233509124]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear26 : pts26.all clearQ=true := by decide +kernel

private def pts27 : List ℕ := [233520325, 233520681, 233520863]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear27 : pts27.all clearQ=true := by decide +kernel

private def pts28 : List ℕ := [233554297, 233608140, 233634461]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear28 : pts28.all clearQ=true := by decide +kernel

private def pts29 : List ℕ := [233663824, 233810010, 233821220]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear29 : pts29.all clearQ=true := by decide +kernel

private theorem none : P.all clearQ=true := by

  change (pts0 ++ pts1 ++ pts2 ++ pts3 ++ pts4 ++ pts5 ++ pts6 ++ pts7 ++ pts8 ++ pts9 ++ pts10 ++ pts11 ++ pts12 ++ pts13 ++ pts14 ++ pts15 ++ pts16 ++ pts17 ++ pts18 ++ pts19 ++ pts20 ++ pts21 ++ pts22 ++ pts23 ++ pts24 ++ pts25 ++ pts26 ++ pts27 ++ pts28 ++ pts29).all clearQ = true

  simp only [List.all_append,clear0,clear1,clear2,clear3,clear4,clear5,clear6,clear7,clear8,clear9,clear10,clear11,clear12,clear13,clear14,clear15,clear16,clear17,clear18,clear19,clear20,clear21,clear22,clear23,clear24,clear25,clear26,clear27,clear28,clear29,Bool.true_and]

private def downWeights : (List.range 51).map (fun i => v 50-v i)=[16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] := by decide +kernel

private theorem no_rank (q : ℕ) (hq : q∈P) :
    ¬ ∃ l ∈ (List.range 51).sublistsLen rank, ∃ h ∈ (List.range' 51 26).sublistsLen rank,
      q=156659319+(l.map (fun i => v 50-v i)).sum+(h.map (fun i => v i-v 50)).sum := by
  rintro ⟨l,hl,h,hh,eq⟩
  let d := (l.map (fun i => v 50-v i)).sum
  let u := (h.map (fun i => v i-v 50)).sum
  have total : q=156659319+d+u := eq
  have ⟨_,limit⟩ := cardinality_cost q hq
  have minD : 20236779≤d := RankMinimum.floorD l hl
  have minU : 33683078≤u := RankMinimum.floorU h hh
  have scope : d≤rowCap := by
    change d≤43478823
    change q≤156659319+77161901 at limit
    omega
  have dm : d∈sums [16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] rank := by
    rw [← downWeights,sums_eq]
    exact List.mem_map.mpr ⟨l,hl,rfl⟩
  have um : u∈sums upper rank := by
    rw [upper,sums_eq]
    exact List.mem_map.mpr ⟨h,hh,rfl⟩
  have candidate : u∈upperSums := by
    rw [upper_correct]
    exact (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by change u<56925123; change q≤156659319+77161901 at limit; omega,um⟩
  have absent := List.all_eq_true.mp (List.all_eq_true.mp none q hq) u candidate
  change (decide (q<156659319+u) || marked (q-156659319-u))=true at absent
  have nsmall : ¬ q<156659319+u := by omega
  have equality : q-156659319-u=d := by omega
  have present : marked d=false := negative0 d dm scope
  rw [equality,decide_eq_false nsmall,present] at absent
  simp only [Bool.false_or,Bool.not_true] at absent
  exact Bool.noConfusion absent


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := RankAbsence.answer
