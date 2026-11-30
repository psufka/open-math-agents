import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private abbrev cap : ℕ := 78145723
private abbrev rank : ℕ := 6
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([233894097,233905680,233922515,233928217,233979777,233990557,233992348,233998195,234032525,234043204,234043255,234044360,234046141,234076071,234092282,234101525,234205486,234227392,234260203,234266960,234371467,234371525,234371576,234372000,234372572,234375305,234375363,234379553,234380371,234383180,234383518,234383713,234384336,234388588,234391738,234391847,234392271,234395825,234399537,234407480,234407939,234412066,234418518,234429148,234429206,234429630,234449419,234455369,234455420,234457647,234458306,234464229,234477626,234477821,234478360,234489732,234489783,234490612,234501496,234501588,234505848,234522599,234533807,234534231,234536635,234545583,234557998,234566565,234569149,234569258,234570305,234572987,234617651,234618558,234626830,234629481,234631353,234636952,234652014,234657132,234683311,234687465,234690513,234697624,234741434,234743215,234747243,234777532,234804991,234805042] : List ℕ)

private def qp : P.all (fun q => decide (156659319≤q ∧ q≤156659319+cap))=true :=
  by decide +kernel

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap :=
  of_decide_eq_true (List.all_eq_true.mp qp q inside)

private abbrev rowCap : ℕ := 44462645

private def pack0 : Array ℕ := #[0xcdd138e,0x5e04a731459,0x35e054a4a381356,0x444a5a44a03133a,0x7ee0eca97a2,0xaa2947a,0xd8997b5,0x0,0x1da0362a6228afb15e0,0x66d8aab132d,0x63ecbeb94c3,0x419e71f8d77998b,0x134e,0xcb9979e,0xadf94ef,0x10bb1a66,0x2254,0x106918cf,0x13b3,0x11d613c0,0x203c,0x2554,0x0,0xfe5941d,0xdcd152d,0x43f86da0c1e9354,0x3e387860bc593c6,0x3b66608cb049352,0x120d1b7c,0xb1295db,0x7410adb9573,0x4e3c9ab930a,0xda7198d,0x12f8171c,0x138c,0xbec9667,0x0,0x1504,0xbcf14fe,0x11f0215b35a66954ae0937e,0x11e5138a,0x19bc,0x1586,0x7d0cf97983d,0x0,0x19e4,0xd8f169d,0x7868b979700,0x1312,0xbe61465,0xb8613d6,0x964ccc81517,0x23a4,0x10f018ea2c5c51c097092c7,0x1c862e265a44ac694f4,0x7ee09d4139f,0xc59155b,0x0,0x34dc566ca7d9375,0x3f9a7740ed01666,0x19f0331e5a68a421343,0x78f0cf813ab,0xf9919da,0x1db52d7a582ca3d144e]

private def pack1 : Array ℕ := #[0x7864bec17ce,0xe121646,0x43307874a6e933d,0x6750ce79325,0x3c407004c9b136e,0x7174cc597a1,0xfc01ad4,0xbdb949f,0x7020aeb94ef,0x42d46914ce81699,0x3a166a00cda14fb,0x10681e1c,0x1948,0x7d48bdc16da,0x6bccc341709,0x241a431e8638f821578,0x2c54576ca5c1304,0x6534a6114a2,0x1781,0x42187ddce7619c8,0x10f09e18,0x1c39,0x0,0x5ec0a0092d6,0x0,0x1c0432a25e78ace1355,0x15131bd2,0x97c0b901552,0xc041779,0x1be631345618a3e12fb,0xa038d721a11,0xab5933a,0x7654b6e95f0,0xd9a1391,0x485a6730a9094a0,0x9b79353,0x9604bdb14c5,0xcf198ed31ac5474a3c1364,0xbda1554,0x255e439066dcb369327,0x1b92,0x0,0xbdc9574,0x12b2a3df3f606820c2a179f,0x87c4dbf17b1,0x19ba,0x152d1c3b,0x2a44435c5b00b1e14a9,0xb1d9599,0x6580bd115ac,0x508496a4c03147a,0x282c,0x1646,0x2198419a5f8ca6e9334,0x8e44af713d1,0xae613a9,0x6328c35939e,0x7e00bf515cb,0x0,0xa878aeb937f,0x39506f18b591653,0x742cdd815d2,0xc9b9893,0xa018cd213e5]

private def pack2 : Array ℕ := #[0xd481913,0x147a9af333de5acca6093bd,0x0,0x69049a91304,0xbdc1334,0x4b586664a4692a9,0x12179386,0x81c0c7294b8,0x2e145910ad014aa,0x47286e28cdb9781,0x0,0x0,0x180b,0x3214637cbcf96ed,0x12f81e31,0x7144af7150e,0x8e90bd995f3,0x6844a8b14d5,0x65e4c809768,0x347265449ed93d6,0x59f8acd94b7,0x6574a9092f5,0x5d84aeb93bf,0x10a51ca4,0xc751466,0x0,0xc7b13ad,0xd461388,0xcb896d2,0x0,0x155d,0x0,0x44fc5d64a6313d2,0x980d12613a6,0x59a8ac71345,0x198c,0x226040cc5edcb2712ae,0x101a1d0932866154aa314e5,0xcda1843,0x19b8,0x86b90241459,0x198f2c7a52a4a4793c2,0x135f,0x309a5e80aef94b5,0x3f2c7d40c0d97f3,0x6fa0de71acb,0x312c5720adf138b,0x8334cfa182f,0xe9c197f,0x14bc19b6,0x2a593c324f049d813a6,0x644cbee1349,0x16b3,0xb3695a7,0xa104a54931a,0xaaf138a,0x7870a0592c2,0x147c,0xf591291,0x21d82c8851e89de9346,0x0,0x71a0a491352,0x1c46,0xd0c153b]

private def pack3 : Array ℕ := #[0x1c45378a6218ac99386,0x14c9,0x42a47144d669a2e,0xc001323,0x1d7e3898689cb371401,0x13029529,0x68e4a6b93db,0xfc698e0,0xb9f145a,0x0,0x3af85584a351366,0x1d75,0x0,0x0,0x3ebe5ed0b721349,0xe5f1b24,0x14a421da,0x109499b5,0x1d4732c05384a291364,0xd53190c,0x1f84,0x118c1ad02f3a59d4aca958e,0x10eb9748,0x2a1e,0x1d6c,0x1476,0x1a55,0xa018fde93a6,0x165d,0x1c51,0x3b606b3cc1e95c4,0xed29d9a35c05b7cafd9368,0x366e5d5ca651445,0x68e4d13952d,0x1066954c,0x43ba6634cac14c7,0x16bb,0xdc5180f,0x325259c0a2b1334,0x35966930ba01506,0x7f18c761598,0x1535,0x1458,0x75d0ce49928311c60d0b26139d,0x21dc3f7a76b8de01604,0x0,0x1544,0xb3b15bf,0x3b4a66a0a271352,0x1597,0x1e1a38b25afcafc136b,0xd9d15e2,0x11c6a262,0x876107013d6,0x1a41,0x0,0x8128be094da,0x13f1,0x7e34f2b18652b2652449d4939f,0x136a,0xe1095ee,0x0,0x75d4b2693f0,0x6a14c8998312e8c56f0aa99452]

private def pack4 : Array ℕ := #[0x1fd534125a7cadd13d6,0x94b0c7716ab,0x72f8d7a14e4,0x186d2df6575c9b2933b,0xa358ede9d963618584c9d11366,0x8c50acb1493,0xd5318dc,0x58c09c49317,0x217431e85ed0a209439,0x21d7,0x199d,0xcda96c1,0x0,0xd2a998a,0x13a6,0x3b706b50c05179d,0x0,0xc1e9381,0x0,0x1ba031785de8af914f5,0xbb21320,0x0,0x0,0xbc892dd,0x0,0x8388d6613be,0x14de,0x108e952e,0xa648f0b9cef,0x328662d0bcd1465,0x14bc1387,0x325a5a80ab993c1,0x277a36946b5cb9f1385,0x3eec6b90abd13b9,0xfe31daf,0x10b8135b,0x7f48edb138a,0xeaf15b4,0x241f3b5c58c4b02143d,0x10d89367,0x76e8c061610,0x0,0x1afe,0x1f99,0x663cafa132f,0x1fa3,0xedd1532,0x21f1,0xdd797a3,0x762cd6918b0312a5f38b9715ed,0x398c644cbdc131a,0x1214149b,0x474a665cad6158b,0x16982a365458a82131d,0x49fa6ab8b7d95f7,0x16b0,0x0,0xcd312ec,0x21b4,0xa81cbda1529,0x14ed,0x17ac,0x1f9c336a5e48b20937f,0x4fde7fd0f1d9311]

private def pack5 : Array ℕ := #[0xd35957b,0x1594,0x5e74a8914e7,0x3bb8708cd151632,0x6164c299782,0x6b30c7993bb,0xee014e1,0x1d743314543ca609370,0x5904ab51320,0xdb9947f,0x10891c51375066d4c4b92c9,0x486e6b3cb8f92f7,0xea918ac,0xca312d0,0x211d395468e4be39320,0xd5d94fe,0x32365bf8b4a132c,0x19c8,0x1a92,0x43b263e0c519562,0x8f14a73142b,0x5eecbd813f9,0x785cd169488,0x63fcbbc934a,0x5650ac5940d,0x8770ad193bf,0x77d0b77154b,0x43147778ade144b,0xa61949e,0xb65947d,0x3c166f70acb9388,0x1bc6,0x0,0x36b05b48a9913fb,0x6fcc9c71367,0xa4f135c,0x0,0x25f5328064b0be0931a,0x4b0066409e21370,0x10e21db8,0xa8d936a,0x0,0x19d5,0x7eb0dd0134e,0x23d8,0x12141cab,0x1497,0x90d0d5d14c6,0x0,0x1a93,0x25fe36785f24bc99517,0x184e,0x1805,0xce517cd,0xbae12ff,0xead185930725eb0b1b14db,0x325e57b4a6293f4,0xbdc17b2,0x6628c0b1544,0x543e5904b109594,0x46c26e54b9f14e8,0x5680a4e93d1,0x424a6074aff14ad,0x14039984]

private def pack6 : Array ℕ := #[0x197d,0xa7714c1,0x1605,0xdb393bc,0x6318b4614d2,0x255039766b34a7192d6,0x74c4b4b959c,0x194f,0x5ab8a3a1385,0x3c2e6e30dc59aa3,0x983522b1384,0xeef93f7,0xe741618,0x1b09333a65d0b1415e6,0x218a,0xdf21438,0x57e8a441400,0x13ce,0x7664cb89494,0x43b466e0bea9601,0x19a22fb4573caa413e2,0xfa8935f,0x1b81,0xaf195bd,0x2b845654a071330,0x18c4,0xbc91328,0x547e8858b4c9531,0x78a8c50950b,0x0,0x77ccb9714e5,0x141393e0,0x32f862a0ae89530,0x1bc5,0x1f3137b658a8a8b1368,0x0,0x0,0x66b4a1c9405,0x0,0x8da4c309572,0x86ecb78140f,0x1bab,0xa6d93a4,0x96b8eae9649,0x12ff1fb83f4c7ca4f1d94d8,0x14b6,0xa689305169c,0x52e06e54d651681,0x3b407638e1195f6,0x199f,0x2984,0xcbe9469,0x134e,0x162d,0x8d0109a1372,0x6318b7e169b,0x1539,0x49bc86d9069159c,0x1f1c,0x23ee40085ab8a7214da,0xaba1321,0x875cfcf1d7c32f250f89de1384,0x8648eef962c,0xfd49dec38ce69b8b2115a5]

private def pack7 : Array ℕ := #[0xf161697,0xd3696b2,0xac91385,0x53b676e0ec89856,0x5e14b6e12a0,0x178c,0x20db,0x27c337405d8cb141357,0x806ca621382,0x4c58572caba136c,0x0,0x552ca71140e,0x1e0332a05c74b2c9365,0x13b3,0x16d4,0x85e8abb92ca,0x3a4a6514a829441,0x6d1ccff18f7,0x69c4cd694bc,0x12c01535,0x3ed07288a9a9360,0xb6f9346,0x1859,0xcdb931d,0xebc1d5035145698abb1312,0x0,0x10bb1c7b,0x1c49,0x12e59fbb,0xb6c14f1,0x20ea38ba70dcd319308,0x34625c18a611418,0x23b33b465c9cafe15f9,0x6014ab914c0,0x7c60dd59a45,0x0,0x59a4a6313e4,0x57b4a6293ab,0x664cb33949d,0x6338af2935e,0x1451,0x4b567290d651947,0x144f,0xeba96b6,0x136f,0x47268e2cd461512,0x14f1a3ee,0x0,0xa7793bc,0x0,0x13e593b4,0x25a3,0x62bca7b1375,0x8014bf59385,0x17b9,0x90691c5a1d7,0x0,0x42ee77b4be69643,0x6b8cb5814d7,0x19c8,0x394e6d3ccbe1592,0x29ba,0x177b2b665388a1212bf,0x208b3a345ec0ade949f]

private def pack8 : Array ℕ := #[0x4668836cd4792c2,0x9e88bcf1641,0x2a68530c839c9cd92ca,0x3a4a666cc5913cf,0x67f8bbc96c3,0xe531586,0xa1412331365,0xb4d1377,0x23873a5852ac9cc1315,0x1a8e,0x13c3,0x7654d93154f,0x6c50b461381,0x1310,0xe511360,0xcfe1337,0x1d9237a86798bf5136c,0x2187,0x6f14d4517b9,0x91f4bf2154b,0xbe715d2,0x19ba,0xca21463,0x6dfca631333,0x17ad,0x5e88bcb966c,0xa9a147a,0xac59371,0xd6519c0,0x10849801,0xccb9698,0x47945f08aee94c3,0xbd4173f,0x57a4ac0135f,0x670cc599897,0x1664,0x169b,0x5dc4b149368,0x5eacb4d954e,0x483a7684a7f93d1,0x0,0x25922e9c5318a0612d4,0x10eb9336,0x371258b09c71364,0x38ce59a89da139a,0x8de8a9b9536,0x1c5f2eb05580a7513c0,0x232935ba6b2cb931592,0x0,0x5e84a2f9346,0x1a472e7455009a412d2,0x466874c4e96950e,0x2a05,0x15341589,0x97c0a9114dd,0x17d1,0x9fb4cba1558,0x14281365,0x6748c619724,0x7ca4da69951,0xf329340,0x10f51e33,0x17ba2f265aacaa7950c,0x7444cac1573]

private def pack9 : Array ℕ := #[0x24674742791ce26975f,0x706cc7816b5,0x36e25694a151337,0xec91bd4,0xe179971,0x4c7864e4abb149d,0x0,0x14d71579,0xe5d9759,0x19442f9e5ed4a6013e2,0x6d64bf5947d,0x2796,0xd519378,0x159d,0x67c4ae994cc,0x2a01,0x0,0xcc794a9,0x994cc8d17d9,0x4fd26b7ccfd955e,0x0,0x6c68bb094b0,0x19b1,0x6ce4bf19346,0x1be9334a5dc8ac01401,0x331e5f08b299549,0x1547,0x32e65f38aff9463,0x19c32f585e34b9996f22dda53d0a061368,0x770cdb69777,0x12d01d39339e6660bd99699,0x7ee8bad93e7,0x10b71e1c32ca5eaca8d94da,0x87b0dd71b31,0xbdb9758,0x12d5233c3b445b10afc14c7,0x2578,0x6658cb4962a,0x4be65b54ad39540,0x9630edc94ac,0x16fb,0x5d44b749479,0x0,0xdd09840,0x1ca3,0x1e253a205998a689363,0xaab9547,0x14f7,0x6cd4d45937a,0xc75182f,0xedf1ca62ffa560499f932f,0x11d09d9a,0x1bb1,0x51d085c0c089617,0xa68cd4719a72fe058f0af292ba,0x0,0x7ef0ce01999,0x33e26530c1c15f9,0x29ae4f165e44a291424,0xb5e92c6,0x7690bd415fa,0x2fb25880b071427,0x13cb1579,0x131e9574]

private def pack10 : Array ℕ := #[0x0,0x2ee25c88aac13f6,0x10e3973c,0xb1994c0,0x1b0f,0xf1a150a,0x3f5e5d3cb031524,0x54367764ad8141b,0x42e66c68bb09696,0xcd898aa,0x1066953b,0xa00cde09314,0x6c5caa49414,0x8f48bcb1692,0xa431323,0x3afc5bc8b139470,0xf24942a,0x10e9a172,0x0,0xb8194da,0x1c31,0x7eecdc3932f,0x0,0xd901948,0x33306020a271352,0x2119,0x85b8cd21639,0x630cb36144a,0x6690af81479,0x0,0x10d998ac,0x898ca2a133f,0xcbe978c,0xde095ca,0x3f365b68b4a14ce,0x8ea502599e2,0xead9316,0x3b7c66a4c3c1550,0x84c0eea92b6,0x3c4a6d50bc4139e,0x21ab,0xf18963c2ae254f0a5b9338,0xa6d920e1832,0x0,0x1f93394854e4a41131f,0x349851b0a121324,0x9e78ebf9b26,0xeba964b,0x1a8c,0xc579757,0x207d,0x1b5d,0x39c06d2cbd013b5,0xce31697,0x298052a89d31317,0x96390d79d04,0x36446b20ad19588,0x33725818a231381,0x2a1b41a068b0c571893,0x7e5cbbb9514,0xe489731,0xe2f9934,0x14019696,0x238d3aae6468aaf948e]

private def pack11 : Array ℕ := #[0x38e66674b971302,0x359865a4b8e154c,0x5df8b841696,0x120f18aa,0xf299a24,0xc5a18132fb85d449f91334,0x763cb7294f0,0x51b47fa4b4913c1,0xdc39355,0x2dda589cafd94d3,0x1fc6,0x7744b13954c,0x37085e58a40938a,0x37025e88a3e13b5,0x3f9a76b8b02139f,0x194e,0x157e,0x158a,0x3b6a582ca429409,0x108d159f,0xa9310c393ca,0x6c00cce9347,0xe509aea,0x0,0x2834,0x63a0b929393,0xebe9b5435126348bc41379,0x0,0x66a4c971652,0x0,0x471c8668db29356,0x0,0xbc8943a,0x139f,0x3f046ee0d621416,0xbda1571,0x0,0x175a,0x73e4cda9926315860e0a3f13a9,0x0,0x38886ef8c9c9465,0x12f91d54,0x54467410bce9620,0x1477,0x34585b389ec9306,0xd9e14d5,0xa02cf011821,0x6e40a8893f6,0xd989481,0x13a2,0xdf51800,0x6eccd679343,0x6678c8c9721,0x1bb534025a78b4b1367,0x11cf1320,0x3ae2666cbbc944a,0x85bcdc797dc,0x5fa4a4313ee,0x684caa09327,0x0,0x1627,0x18c3,0x10b9154c,0xc0b93f3]

private def pack12 : Array ℕ := #[0x1ad8,0x10ee16ab,0x12fa1a18,0x1dab,0x0,0x0,0x540e6374c001597,0xdc99466,0xc6196a9,0x0,0x4fde63c0b9116c5,0xbb215b9,0xcd713aa,0x6fb8db5137a,0x21e532ca5c8ca7093ca,0x163a,0x1ca138ea54cc9eb136a,0x13b4,0x48965dd4ba69343,0x32825edcad01393,0x43f66dccd44931b,0x485075d8a23139f,0x7f20cdc1571,0x0,0xff19ae7,0x12179aff,0x76c0e8617a0,0xddf16c3,0x6704c8a97cf,0x639c9b99303,0x0,0x2f945eb0b671476,0x3b3e5ea4adb9448,0xf0118ab,0xcc51918,0x7ea0bd99594,0x1b87,0x15041bea32a45dc8b499535,0x21f4,0x3b206718c57159b,0x0,0x27f035205ce8ac2131d,0x93c0ebc1d71,0x5a58ad793f8,0x6004b9d96ab,0xfd01878,0x1554,0x88e0d0113dd,0x13c1,0x785cec419d6,0x0,0x20203a906dd0bf5163c,0x0,0xa559382,0x441469c09bc9374,0x1b30,0x42e05dd4a9c1488,0xd441717,0xff91ad832e66160c03977a,0x1d9b,0x88bcd7219e12aba523c9df1320,0x5430833cebd9722,0x358867b4adc9562,0x1b83]

private def pack13 : Array ℕ := #[0x21ac402e798cd3417c9,0x50005f64b859537,0xc56146f,0x1ca1,0x7688c2812d7,0x470a5e48a79931f,0x1d7a,0x432a6a24bff1690,0x10f2930b,0x0,0x43e264e8bc79533,0x6e10a3c1354,0x1550,0x3cf45df4ad01586,0xdea131b,0x3aec6510b6b15ac,0xc8914cb,0x13109565,0x198d,0xc931410,0x4bfc89a0f94970e,0x1d9d,0x8344e5a1323,0x6c189b992e2,0x4c0a8140af514f6,0xee39b8532c6650cb8b937f,0x11c39d7935386718b7293ba,0x6654b2a9433,0xa889390,0x16f9,0x0,0x60dcb9d943d,0x0,0x7868c561373,0x88e10b69d3d,0x1f8f,0xcbe9356,0x884ccb51694,0x8080ea41b25,0x1d77,0xfae9765,0x3e8e63a0ba913a8,0xd9815ce,0xceb935c,0x190c,0x238a300e5cb8b9516d0,0x2cb05704ab0945d,0x149b,0x1997,0x0,0xa201349,0x1db5,0x8440caf93a1,0xf90954a,0x23893aba695cc3116d4,0xdce9830,0x0,0x5db0a1792bf,0xf321cb6308860fcb2514bc,0xb0c12ed,0x24e2,0xbc7956d,0xd4f162c,0x2385]

private def pack14 : Array ℕ := #[0x0,0x1355,0x13aa,0x37ae68e0ccd145f,0xaab154c,0x198a,0x0,0x1820,0x1334,0xec79772,0x2ece5c20ad2954d,0x62a4b7915fd,0xa7fcdb69999,0xc6894c5,0x2a9e53c099a932d,0xcc297432d2253689f29390,0x1475a7e7,0x1536,0x15e6,0x176d,0x1545,0x8938eaf1995,0x7540bdb1462,0xbe016cc,0x31da5cd89de132d,0x406c7d94cdb98bb,0x36d66ce0a671362,0x25a3320254b8a5a144b,0x10b698cf,0x1d4d30985e7cad19385,0x195c,0x47166dc0c861461,0x181d,0xa804b1a12d6,0xd569744,0x341464a0aa49429,0x0,0x13f4a0fe,0xeda9895,0x19732fe45c34a041331,0x836ca9a145d,0xad31329,0xdce9532,0x1727,0x10711f5c32f25eec9e8931c,0x14c39d773adc6498bcb96fb,0x1537,0x975cdb697b8,0x25c1,0x170e,0x66e4a6e931f,0x8efcebd1383,0xa8111d4941f,0x0,0xbd09360,0x0,0x27ec,0x8e78a2393e8,0x1367,0x146b,0x12cd9bc4,0x150194cb,0x0,0x0]

private def pack15 : Array ℕ := #[0x47067798cd6136c,0x13f595b6,0x1b70,0x0,0xde71aca,0x51a662a499a92bf,0x14ff9516,0x0,0x9df93a8,0x3fd05decb7e9691,0x4fce6118b941534,0x6f40db79664,0x169b,0x1dd037ae5898a729388,0x5c1cb17131c,0x42da66e0cd71914,0xb4712cb,0x7c84a8e93d7,0x10eb94ef,0x362c58b0a7b147e,0x1b6b299c51d89da12d6,0x6f24cd3998c,0x3b7a6828a6d130b,0xb9a1592,0x6ec0c9713bb,0x38c05e3cb521467,0x6e94bf9137a,0x0,0xccc1716,0x8e18d2414ee,0x1758,0x65e4bdd9698,0x1bda365a5a08b1a9558,0x444650249b29343,0x218037506b14b9c1476,0x8e24a0393e5,0x8f1cf0c9340,0x0,0x332062b4aef13d2,0xc829449,0x3f706540bbe1535,0x0,0xaec13b7,0x16ed,0x1da034f466ccc6897382cb857d8a9d931d,0x75e0abb1509,0x44746638ba593c0,0x0,0xcd1979b2ae254749ee13b1,0x1bac2e025acca7e1348,0xed09533,0x4bac6658b6615f5,0xd6697d02f165630a149359,0x3b686650abb1342,0x1b89,0x11df14b4,0x315259109ba131a,0x33546664baa135e,0x861cabf939a,0x0,0xeaa9691,0xf0d93c8,0x5f94a10933f,0x1542]

private def pack16 : Array ℕ := #[0xa860bc61595,0x33cc5f08aa81403,0x10ed1ae5,0x0,0x5000670c9be92de,0x5f38be49338,0x8608c66945e,0x5654abf1427,0x6728bd59415,0xd989315,0x0,0x18bc,0x5ec8b8e1461,0x1b17,0xdc2140f,0xcc096a4,0xb50959d,0x7688eab9368,0x5950ac71532,0xb5214dd,0x244a44a252249a19312,0xdc516b0,0x1e9531144f949bc131a,0xeba9945,0x966d01c9b97,0x15e5,0xe531635,0x222435e06540b9695d2,0x47067d18cbf9641,0x8e1cdb293e6,0x1dae369e6a38ca817ce,0x33666080b9c13ba,0x1d2e2dec5974aef9584,0x0,0x523e6e58b9c15bb2b6c5690a4a1336,0x9674bcd9697,0x2a003ab45c04a6a9348,0x11e1959f,0x138c,0x112a1caf,0x4fd066f4ae492bd,0x76c8e8c158d,0x54066ca4d4093b2,0x80f0d4b9965,0x5e94a0593b1,0x7564dcd173d,0x9facc349374,0xc5f15b2,0x16d2,0x31f25db8b8f9525,0xdb61823,0x4834665cb53152f,0xabf9410,0xf8516e1,0x7fa0eaa958b,0x6674b3194aa,0x1b6f32d65900ad1158b,0x194c,0xee81626,0x3c94674ccbf93e2,0xa141373,0x295c33765ea0bcf1734,0x0,0xe5f1c32]

private def pack17 : Array ℕ := #[0x33305808a8f9490,0x5684ac81586,0x0,0x1aa6,0x525c667c9f5134b,0x12799689,0xb90945f,0x11c215eb,0xb2e12a0,0xa3893fb,0xa54ccb3159d,0xcac13be,0xf241532,0xa7a933e,0x37f05748a61949b,0x7894bb99740,0x86ac9c3931a,0x75d4ad694d7,0xcf013ba,0x4c4078b0ecb1778,0x7e4cb849431,0x6a24add9494,0x147a,0x36fc5ad4ab0135e,0x0,0x8c9cc389724,0x0,0xcde949d,0xdad1315,0x943ccca1550,0xa601317,0xc1997a5,0x717cc77132f,0x22f7395e6d909e19338,0x298c4b1e65d8b919342,0x1cbb,0x2a0143be6980d2398f92eea5db8b6b13c0,0x10e49a97,0x0,0x8ea0d5193da,0x27e93f8e61f0c2416e1,0x1fb1386a6c38bb41389,0x0,0x171f,0x151e9a24,0x6874c7b150c,0x0,0xc9b942d,0x14ae28253adc701cc0a145c,0x868ccb3172c,0x25f036da593ca16934b,0xa481335,0xcf795fc,0x1f8b3e4467b8ba71514,0x1c2c,0x81e8d661778,0x1d99,0x17d6,0x49b66ea4d0a1523,0x0,0x12c21b81,0x0,0xe6e979f,0x54c8998130f]

private def pack18 : Array ℕ := #[0x8db0d2c1777,0x48948e10d2115e8,0xd6293ff,0x131a,0x75d4bd295b6,0x43b24f589e812ff,0xd949470,0x0,0xbb015d1,0x1773,0xaca1408,0x338a6604be71777,0x1548,0x3b366870ae81429,0x53fc7194c9314c3,0x5eb4bcd15b6,0x1ace,0xdc1979c,0x9f98d269545,0xac11360,0x1d5632025dd89e19367,0x1f42,0x9e7932d,0x3b106650b669340,0x16e9,0x0,0xeac93da,0xd5594b5,0x70d4db51b0e,0x1696,0x10ed9bda,0x1893,0x53427678d0e98f6,0xa6c93ee,0x6568b6a94c4,0x297243a86510acb1353,0x13c49b8632cc5e70b1394aa,0x1738,0x257e42e452f498492ac,0x20fd3f7866a4a869447,0x43bc5d38acf1584,0xece97d5,0x145c,0xbc8972d,0x7f18b711645,0xdc29369,0x1b0d34a85e8cad0935c,0xc8f1515,0xef1175a,0x6574c12977c,0xecc983c,0x42f659cca4093ed,0x8e10de513cb,0x5590a111382,0xdc09aa72a8e50309e5134a,0xbd296ed,0x5c349eb13b6,0x16f9,0x623c9e8932f,0x1d8a38ec5dd0a6a9393,0x12ce14f5,0xf6f1712,0xccb9571,0xaae139a]

private def pack19 : Array ℕ := #[0x98811c2168a,0xa9c94fa,0x5dfcb8293e6,0x178c,0xd2b96e4,0x2cee5918a219321,0x20cd402466a8caf94ed,0x11cb9fe0,0xa7f8a6613fe,0xb90145f,0x7fd0efd19942f245c24b2813e2,0x218a3c3e7720d4e961e,0x13f315d7,0x868cb4c95bd,0x7770b1914f1,0x1c4b380e62b8bad9723,0x1761,0x1f8b,0xef89657,0x1bc234666588b4b13d6,0x3aae65b8b151352,0xfd012fe,0x37b26da8a1f9361,0x1293974a,0xf0b1756,0x7620cb11309,0xaea1447,0xa00930f,0x25bc3b266ff8c5b964f,0x6924cd3945c,0x19ba,0xd7d9689,0x8e90b4f9437,0xd2a1831,0x35b06584bd11742,0x1471,0x0,0xc1e17ac,0x6b7ccac96e32a5454849bb1327,0xbba176b,0x3dcc69a0acf93de,0x3fa86870aca1364,0x7ef8d8917bb,0x8e64e50995d,0x425676c8c28165d,0x220842f676f0bbb9674,0x7698d609574,0x10c39a89,0x8794f279b9a32a45c48aed946f,0x1763,0x25643152570c9d3136c,0x133a,0x10f61c37318c5ce8a7d1478,0xad0154b,0x7e60dc7934e,0x1ebd,0x5bd0b571443,0x94d8ad39421,0x816cec01ced,0x14ff1329,0x3ed66a70a6e1396,0x1a86,0x3c3e7550d6a98e3,0x9f992ad9373]

private def pack20 : Array ℕ := #[0x31085fa4bf215eb,0x66a4c371551,0x1c07,0x6dbccf2937a,0x9560ae893d3,0xa399339,0x0,0x1d042f9a5eecaea15be,0x11a012e0,0x36d46980b909311,0x86a4b48944f,0x6bb0c8f15a3,0x167d,0x6d9cc2417e0,0xa844a3c932c,0xca99937,0xecd1cf7,0x247434b85d74ae414c2,0x13fca442422e58f8ace1474,0x7144b9d95ee,0x41fa6e08a38943b,0x9158c339844,0x3dfe7674c5b9426,0x4b2868e49eb132b,0x18c3,0x59a0b279376,0x3fec6e14b4f95d7,0xe5217f8,0x6df4be316ab,0x1450,0x1dde3b885c58b1a13e6,0x35185f68bda15e0,0x56b89939283,0xd609571,0x52ea66d4a7f1382,0xb9415c2,0x153f,0x256432ec62a4c0c9359,0x5e74a199334,0x658cbba9510,0x144b,0x1601,0xd9514c4,0x174b,0x0,0xfe999a1,0xf841990,0x9580fb597b1,0x1c0e,0x218c3c6a76ecc469789,0x2a13,0x234831ca5fa4b8f13a7,0x73b8b0c94d4,0x52f07dd0e0e94a2,0x13fd9752,0x6fe4b6695d1,0x7550d6b14b6,0x0,0x0,0xd791660,0x1545,0x0,0x2537,0x66e8c6d12f8]

private def pack21 : Array ℕ := #[0x36fe6a6c9eb132d,0x1eb1,0x118f99a3,0x9794dab152e,0x6f64c41942f,0xb609434,0xbc59350,0x23cd,0x0,0x3e086578a86937e,0x1b4a,0xe259754,0x159c,0xd0292f5,0x3c8e7138de89929,0x1961,0x9928ecd98d531245accb4c1579,0x261835925dc8b8b1563,0x7e60e0e9a36,0x1742,0x4c586e0ca4d9361,0x334c62c4a7f134b,0x7600ca19537,0x58a4ab11381,0x12bd1dd738845eacb7e154c,0x178e,0x5cac9a0131f,0x1d7a,0xddf9593,0xa9e9444,0x6694cc51757,0x1621,0x0,0xe289325,0x178d,0x17152cb85500a18135a,0x1526,0x245834c068e49b112e4,0x61d4bff942d,0x33425d58a221328,0x1d83,0x6120bdf169a,0x15e7,0x7550bc496af,0x0,0x3c2e6ab4bf2171e,0x15f8,0x641cbee1497,0xf531c7b33ca5d48b24162b,0x8690c4a9573,0x1ae6,0xb5315c4,0x7ac4be69515,0x9608fc61847,0x12f2994a,0x216d,0x12fd,0x8da8b1794f1,0x479a7660c1b1732,0xaa79440,0xbe094ce,0x0,0x22733ace712cdc01328,0x567099b9310]

private def pack22 : Array ℕ := #[0xec914d5,0x1f1e,0x102d93cf,0x14ec,0x6f009b1932b,0xa771369,0x21b9,0x12d4,0x94acacd14b8,0xcaf9842,0x6ea0aba9332,0x4712894cca61772,0x462674ecd571382,0x7d60d0e9793,0x1990,0x80ecb9a156e,0x95f8d919896,0x21c43a80666cacb157b,0x6460b2895af,0x10e81356,0x11b31578,0x11259fac,0x30445970aab9439,0xf8618d2,0x11c91360,0x10199522,0xa861444,0xe7a1561,0xa781373,0xd771540,0x728cdee194f,0x423a6f18aa61330,0x31526068b8f12d8,0x1da53a6666e8ccc9328,0xec19d6935166710b9b972b,0x66b8b649334,0x131721273d72763cd5f1691,0x83d4bd11643,0x2d4c544ca731421,0x85c0ca714b1,0x108498a6,0x0,0xcea176b,0xdd01736,0x6b14cdd142b,0x1a3d,0xcd117bc,0x3310647cc7a981e,0x8e84f1c194a,0x51f07184db99a77,0x13ac,0x32b85cc4b6e937a,0x1f1e3b307080b991461,0xb9713ec,0x7e04ad8938e,0x12901ca5,0x6e00b6395ec,0x42c054f4a8b12b2,0x1d692adc54dca2a93b5,0x94ad1841e47351a5a90acd143f,0x190c,0xfa41325,0x2ee44d58994931f,0x1189a1843b625aacb2c1382]

private def pack23 : Array ℕ := #[0x43745bd0b1f9526,0xa35142d,0xb1a93e7,0xf1d98c1,0x153f,0xcd118ff,0x33625990b1e1365,0x708ca0c92cc,0x12cc1859,0xd24978a,0xa261427,0x111d19a5,0x11c01641,0x60c4b4a14e0,0x3e9e5d4ca421312,0x8088c9f978d,0xc561400,0x46845e149e712c8,0x1501a392,0x0,0x11cf17562d2850c09f113bc,0xcec9533,0x9facc0496c9,0x12be9733,0x23ba,0x2b4451e49c2931b,0x14b1,0x0,0x157f,0x6f44a90942f,0x18fe,0xa830fa51429,0xdb79586,0xd7d19b9,0x6f6cb9f1407,0x4fe874c8d881588,0x85a0f931b73,0xc681802,0x670ca93142b,0x7660ca915e1,0x3ea06688b689326,0xc7b15ea,0x4b0066b8cb197df,0x12999b8031ea57b0a90135a,0x0,0x6de0cae16de,0xba595c7,0x47808c6d10396a3,0x16fa,0x0,0xa1612d4,0x109f9aa5,0xae114e2,0xbc396c8,0xfcc9ab9,0x54367c9cc6d988d,0x21ed42166014ba09659,0x0,0x3b567604a0d12c9,0x28034b3051a8a15941a,0x7f54af694d5,0xc071476,0xdc99b0c2fb852c4a2a1395,0x2380]

private def pack24 : Array ℕ := #[0x7c28d651a0f33c253809ae12bd,0x6774bf812ab,0xa731299,0xc97146c,0x33e25fdca1392c8,0xdc399d033466070be2949a,0x39a45b449c81359,0x1ba0,0x6a9cbec934a,0x395e6984bc59604,0x6ae8a5c93a3,0xcc412a4,0x623cc3517ee,0x72d8d4b99df30925c04aa69313,0x875cca59754,0x19b8,0x15d6,0x353c63f8be39335,0xc099733,0xac9135f,0xd33194e,0x25c9,0x7ee4bc815fb,0x2590,0xa6f0b9b1498,0xa8311d898e6,0x1da1,0x54306aa8b6895f4,0x13d2135e,0x9fd0a931365,0x1dad,0xa000f859892,0xcae1444,0x130e,0x1b9531c65ad49f61326,0x1419,0x6aa4a8793e4,0xd57135a,0xd94149d,0x36f0629ca9913b5,0x1891,0x6e10d5c9a81,0x475886290b7984c,0x4b4087b4b2c931a,0x1d75,0xd529869,0x7dc8c3c9634,0x47107f54cd0143e,0xe3214e8,0x62e8c4696ae,0x1420,0xcb79788,0x34b06278b9812d0,0xa4b13ab,0x2a3a364c6608cb4157e,0x1f1b,0x30385d44a8c12f6,0x1359,0x14111366,0x1dc1,0xcf21604,0x109999b2,0xfaa9440,0xedd9400]

private def pack25 : Array ℕ := #[0x6718aa69383,0x7c6cca196b6,0x8594eac9d3d,0x42e2719cdd19595,0x1ba6322850b09c11335,0x430c5cacb45149e,0x1a03,0x258434cc5480a2d137d,0x1dd8,0x7db8a1813f8,0xb7a142f,0x46d879c4a36929f,0x3c7e6c50c6b94da,0xa061363,0x35f46530c6716e7,0x794ceb114e2,0x18fc,0x6874bf912f3,0x1734,0x62ac97912ca,0xe9299f3,0xc029326,0xcc415a1,0x32e25a4ca9a935b,0x17db,0x6b04cd616c6,0x629cbb8157e,0xb30931d,0x8e111039d78,0xa9f14ae,0x1366,0x1373,0x14b8,0x67fcae11326,0x1428,0xbba15aa,0xa939426,0x0,0x961528014cf,0x75c4d5f155c,0x320a50ac9c69339,0x25823eba6c98cd01968,0x8db4b82960d,0x11e8206d37126298c191395,0x109418ad,0xea29788,0xa7693f5,0xcb8961a,0x21333e205a54abf9555,0x15f6,0xcca1751,0x0,0x3e365e149b3933d,0x1dc2,0x0,0x2f505c8cb2295ed,0x23e73e686524bc9156d,0x12f2,0x1294,0x62b8adc959029ea53c09ea93cd,0x1d1c344a5cc4abd1430,0x8680ff1155e,0x4b2a5ce4aeb129f,0xb9193e7]

private def pack26 : Array ℕ := #[0x180d,0x1f883b946780af29346,0x8df4a9094c7,0x36ae6404a85935b,0x119a176c2e58593caa3942d,0xa2e13cd,0x1f02,0x1402,0xe8919a12b9c5550a761437,0xeb1135e,0xc761643,0x1d6e354c67f0b7e930c,0x14cba387335854e4a34933b,0xc5e934a,0x67dcb6a1376,0x6238bf214e5,0x6aa8ce41321,0xd5495d4,0x219e,0x0,0xc4914a8,0x85ecc489777,0xb2313c9,0x1346,0x1683,0x297743046cb8d0c966d,0xca214c0,0x1f04,0x33405cecaad146b,0xad51455,0x0,0xf2a95b6,0x84ecbc41525,0x14bf,0x665cbc01429,0x14ff296f,0x1f23,0x47a25d44b2394fa,0xec814e7,0x27e6,0xfad96ad,0xa1792e2,0xc519465,0x37426468a9d151e,0x3a865664a719495,0x140c,0xf8398ae2cac53d4a1512a7,0x3efe66cccc49322,0x10d01fe2,0x1b6a,0xa928ca49416,0x759cbcd93e4,0xfc41dca,0x6d9cd89145f,0xa0c8b9893f8,0x7c18aea13df,0x71c0bb213ad,0x0,0x5e3cb6315d8,0xcf0991b31b45e9c9e093bc,0xd2c19b4,0x40be5b70b57936b,0x1d9d316e5cb0ade930c,0x54c26f9cb61158f]

private def pack27 : Array ℕ := #[0x3e046ed8b9c13cd,0x2cae525ca391376,0xf941b85348e62f8b9c169f,0x28493554645caa5135c,0x1754,0xffb9c50,0xe881957305e5a98a901507,0x32aa6248a0d1332,0x0,0x3bbe6e6cd1c1635,0x8744fbd9b85,0xa6b8ed31bc1354e5cf49cc12e4,0xd0c9426,0x4af86f34c9496ea,0x1fb93ac652a4a2713e3,0x279638906e38cd4988f,0xb591502,0x2364,0x0,0x15009ae3346066d4ca717e0,0x3626526897512b5,0x19f0,0xdaf991a,0x4fd2632cbce94eb,0xe27133d,0x295e36345f60b589696,0x1534,0x5d68b9815a1,0x1a362f005d98b4114af,0x7d0cd219499,0x1b24316c5e309e4931c,0x75dcd7914d9,0x10d417c02ed85bb4b13946a,0x1d2b36da60acac0950b,0x95f8d8316ad,0x76d4a4092c1,0x7e40ac39554,0x1949,0x46cc6928a611495,0x6e74b7e943a,0x53c0a15136f,0x5cc4a531338,0xc1a97b8,0x661cab814e5,0xa92d1189b23,0x10ff9359,0x32365874a519314,0x0,0x1419a213,0x3e3a57b09bf1351,0x15ba,0x8ef4dae9536,0x0,0x25813e507414d5215ce,0x1bd1,0x6584ca2931e,0xebc995c,0x23693a20655cc4617ae,0x7c6cddb9571,0x13bf,0x43186884ba2138d,0x60e0ba0963d,0x2580,0x9d092fc]

private def pack28 : Array ℕ := #[0x1f74,0x16472c4054a4a6f93e3,0x11b41f95,0x192a,0x7558cf2996a,0x7698e1b942f,0x75f4a1313fa,0x95f0ed91a47,0x1cd1367c67c0ca617cd,0x6e38d0f929d,0xe0292f8,0x236437de6e68c1793c3,0x35726300bec174d,0xdcd1624,0x0,0x8e18a5793d6,0x122c9535,0x0,0x76dcb1f9531,0x1d54,0x15b5,0x1a5d,0x2e8c5490a0e9319,0xde49587,0x1a05,0x328e6114b9694ab,0x7968bee930c,0x431a50a8a0a136f,0x65e4caf16c6,0x5cbca8a950d,0xf819c4236ca648cae29570,0xfba98c3,0x5e9cba314ae,0x0,0x7750ed0194d,0x1725,0x1f06,0x3e606658b701642,0x1bbc,0x78e8e5096c62b3854cca869359,0x8e951c41482,0x3a305334a6412f9,0x0,0x7088d44931b,0x65b4b38932b,0x6cf0a9812b5,0x2cae5904a7f943d,0xedb9aa4,0xa5b1459,0x3c646490a9013eb,0x259337d46d7cd841729,0x8674c4614b9,0x0,0x7e54e0d1308,0x6748af41511,0x7e14d03163d,0x67e0a84945e,0x75f4a131334,0x3f1e641ca9b13de,0xe821b0a,0x17e0,0x1125991a,0x1d77333065a8ae6931e,0x0]

private def pack29 : Array ℕ := #[0x8854cbb16ae,0x4b3e96550199309,0xab194c5,0x755caff9535,0xbaa9496,0x8df4ae81540,0x5ac4add934b,0xed3131d,0x1a5d30345c78ad0953d,0x551c9da9328,0x760ca4c93a3,0xb731405,0x6114a989439,0x9e7932f,0x4afe7628e021463,0x98bcfe31a1630485530a6713a3,0xd861319,0x89fca301343,0x89a4c4d143f,0xed7160c,0x0,0x819cfe6191c,0x15002051,0xbb5159f,0x12bb94c2,0x3b686420b8a160a,0x13f41359,0xe179998,0x7e78ed0984e300859b4a6692aa,0xc1c14fc,0x11219f04,0x685ca6694ab,0xec315ec2bb854c0a8712b5,0x0,0x40567f0cd521a8e,0xd8794b6,0x211a3b526e1cdb61781,0x4afa7e74df51630,0x3e8076acc4618762ff85dc8b0092e9,0x12bd9e21,0x196f,0x11b29d8533a46048a9d1418,0x15e4,0x12c01c09,0xd8713d0,0x9b61322,0x0,0x15012368,0x2d9c57a4a91943b,0xc8c1656,0xa3b12e4,0x27ea37926694a889334,0x0,0x1cd136146adcbdf1340,0x0,0x476a6cc0d69978d,0x6994b90951a,0x1ab9313e5ee0a74135c,0x8e48ffe14c9,0x1918,0x6134bab14fc,0xdb715a0,0x47327790b1d1325,0x1b83]

private def pack30 : Array ℕ := #[0x66b8b579400,0x7e04a319326,0x10c217d5,0x196b,0x2f2c5db4a4b93e0,0x11f89d69,0x81c0fb6154a,0x0,0x1fcc3e025bacaaa92f8,0x175f,0x1332,0x16fe,0x3b685828a6a94d3,0xce29856,0x9598b91131d,0x7660bba94e6,0x33444d8897812bd,0x5dacb1f136e,0x0,0x37005574a5f13a9,0x433a6924cd492f5,0x113f163e,0xda41775,0x2186,0xcde9831,0x10331ab9,0xf521c86,0x3edc610cb2093fc,0x5facbd2953a,0x18a1,0xef219fd,0x0,0x12171f82309a574ca469322,0xbb7146b,0x1bcc,0x8430a91946a,0xeb5178d,0x257e34d45920a3b12f2,0xd929356,0x9000e331471,0xaba9451,0x11b31430,0x10c49b30321a5ec8b561532,0x77eccb8171e,0x0,0x12dd2425,0x1f7132305668a4a131a,0x37c66c8cbdf9506,0x1535,0x47447178bc21391,0xa719349,0x218842ee85b4d2519ff,0x993131d,0x156c,0x156b,0xfb81d48373a60c8bd496f0,0x1f92367a5af8a9912f5,0x195e,0x890ccd71353,0x102c1fe236606614b691591,0x21843af466e8ca7164f,0x6364ba31554,0x2a2f405665ccbcb1681,0x3b94766cb279620]

private def pack31 : Array ℕ := #[0x1f6c31fe5e88b9b1437,0x54185b04a6412f4,0x140b9f012e1e598c9cf1305,0x6e0cbaf948e,0x25c7,0x1509a7f448bc6048bb59668,0x7558d0113a9,0x0,0x195c,0x4ff6655ca2812dd,0xa3012f0,0xd2d134e,0x37365ca4aa114fe,0x173f,0x0,0x12bd9b7834026108bf113e5,0x2a2252149951317,0x0,0x0,0x242e46c66dfcd8596ba2b9454aca0b13c7,0x14cb,0x6404b1f947e,0x1b60,0x37646770cd414a2,0x7794cfe95cb,0xd871599,0xd9c159e,0x17c4,0x6f34c5495ad,0xbd9167b,0x1920,0x9810eac1757,0xbc69691,0x9478cb3159a,0x1958,0x0,0xcdf96ac,0x8c18ba714e3,0x12eb1740,0x41f6713499e1331,0x19042a4c52f8a4a13c9,0x0,0xdce9533,0x0,0x12fd930e,0x1604,0xcc2931b,0xa879491,0x190c,0x640c9fc13ec,0xab7942f,0x15a0,0x0,0x1f01,0x219d370052389d89357,0xd2e1731,0x195f,0x0,0xfc298ff,0x5c80a8c93cc,0x17f3,0x1326,0x16c2,0x10db99f42c785450a1c135b]

private def pack32 : Array ℕ := #[0x0,0x219d,0xc8394aa,0x7e7ccab97dc,0x4c686f389e59309,0x42d273eccb1942c,0x244439925c20b779416,0x7de4b9f9527,0xf8a19b6,0x4af67374d71974b,0x35625e18a9214f0,0x3ac25ed8b6a130f,0x1372,0x46c66b14b4c93c7,0x1510,0x159e,0x60dcbe4142b,0x66a4aef9481,0x2604342c5d1cb3293f0,0xd86138f,0x2e7e5c88b0f95b02a60537c9bc92f7,0x14eb,0x152f,0x37946500b561447,0x4148583098c12c7,0x7488bba1389,0x8614dd29a41,0x6d20b941494,0xfbd93f4,0x1434,0x11161f6d36386634c969829,0x1537,0x21883ac66614a239353,0x0,0x2014,0x131f,0xfb8176d,0x12d6,0x5480a699329,0x15e3,0x12f1,0x5fecaf294a4,0x6364b5f92bb,0x13cb,0x7c58b4895af,0x3b7464e49e69329,0x3b0a5b04a5392f4,0xfbf1a43,0xae71479,0x7588a67935e,0x1776,0x8384eb3182b,0x1918,0xeb49443,0x6e24cff141e,0xdf5170c,0xfbe93e8,0x6aa4b1e1438,0x20b33fca65c4c8c98f3,0xce49444,0x95eceb29a01,0x36126244ba99619,0x1dcd2f6c588cb019367,0x1460]

private def pack33 : Array ℕ := #[0x11b1a0d8,0x3ef254eca009366,0x1d9a348c5734acf13eb,0x0,0x6680c8896ec2dc85808ab1137d,0x261a3ac25d1caf615aa,0x37046ac8c171373,0x13e0,0x2f1053309a51338,0x11989da5364856c4a97942b,0x7958c4d15dd,0x14b79a45,0x0,0xff41751,0x16e42d8254c09e2935d,0x9638d56182d,0x5bf0a68144b,0x7740b1315c6,0x52a4a011318,0x8dd8cf61915,0x6904c2b94e4,0x1b8a,0x51989f21376,0x2fa85a34a1a138e,0x10889afb320060a4ba7963f,0x737ccb91440,0x2186,0xece1475,0xbce9537,0xdd49ac7,0x22443edc6b04c81962e,0xa68cdc31b8432825b80b4893ba,0x14c69a03,0x1837,0x21c240587688c549416,0x2e9e54c8a641479,0x17eb,0x161f,0x10709faa2e584e589c6133f,0x131a,0x75d4a7012f2,0xc0997b4,0x1733,0xc1793c8,0x52ce6540b1e13b1,0x1b9a,0xa8f13f0,0x1617,0xb9c132e,0x19822f16575ca0193cb,0xa049306,0x2590,0x33466630a311366,0x5c04a8393bf,0xcff98e2,0x46f07120d849317,0x5e2cbba1367,0x8ed0b151342,0xc801373,0x7e48d18195e,0x1353,0xbaa1412,0x8990d1d9636,0x3af46988b78964f]

private def pack34 : Array ℕ := #[0x1ab2,0x5e8cb0c1530,0x10261abe,0x18c230945bf0a9014d9,0x218331345e00b6993ea,0x488e571ca001318,0xc531682,0xa721308,0x7dacbc39601,0xc199413,0x371c5a34a84946a,0x1c7c,0xe3317c8,0x67b4ca498ba,0xd2d1475,0x1b4634c86724ce217cb,0x53566ea4d271769,0x438e5f54b989452,0x219530845ee09dd12ef,0x5ec4bcd15b3,0x279332c05544aa1935f,0x10d49395,0x424c666cbcf1523,0xb7d14c0,0x244a47087100c80932b,0x41ee6d94bdf9328,0x7c38bc1930b,0xa7112a8,0x3a0668a0ce01995,0xd70150c,0xe099b17,0x7de8a911511,0x19fc327a5ea0bbe95cc,0xc64181e,0x6bbcbe7148c,0x53447588b28930a,0x575c9da1292,0xfbe9606,0x22002fd85774adb150b,0xbeb137c,0x5478a5393bf,0xeb299ac,0x1fe83b926d08d8493c5,0x13c9,0x1306,0x7698bca15c6,0xdd89994,0x1507,0xcb09328,0x76b4dc717f82f9e5910ab113fb,0xd21199f,0x2f605c10a029364,0x19f9,0x372a63e4a16134a,0x7694c1513c4,0xa7614c7,0x6914bf09545,0x16e1,0xc819695,0xc6894aa,0x6e04c16932d,0xd8e194c,0x43066394b75947d,0x77b8be416b9]

private def pack35 : Array ℕ := #[0xa8b8d369969,0x5cd0a2e12c7,0x3ed66724c7f16cd,0x62a4bb4942a,0x140b261d,0x13d0,0x17b1,0x1551,0x2967,0x7da09a3932a,0xb7d1530,0xccf1725,0x23123e0c7104a6492ef,0xea815a6,0x42f46e68a711310,0xe3d950d,0x6ec0d149628,0x4410704cdc19ae4,0x65c0a3b13d9,0xd319535,0xc5095df,0x3fe06bbccb593c6,0x1996,0x9880adc9510,0x66549fd13c7,0xf879e32,0x78accfe177e,0x0,0x17d7,0x38346c24bcd1308,0x0,0x29fe3ef65d64a66148d,0x877cba1933c,0x1dfd363c5608a841426,0x6d70c911537,0x27e63ac66d64cc69541,0x1fc7370c5cacb22152b,0x1146a1ab,0x8ed0cb5131f,0x7edcf111369,0x32dc544ca65942c,0x103a9520,0xcb897eb,0x110b1d9f37585eb8aa893da,0x171d,0x3ccc6e14db513fc,0xf2816b1,0x1339,0x19ce30b85744a829472,0x10c19f1e389c65b4a8194c7,0x1c3834865f78a9d1499,0xbb8942d,0x1c40,0x1f6b34aa677c9f512c2,0xdc0982b,0xcd11559,0x1a28,0x17c7,0x1e2a34fe65a4b8113a4,0xbc516ba,0xce218fe,0x1489,0x1c12333c619cb3a94ea,0x796ca5112ef]

private def pack36 : Array ℕ := #[0x4aee7404ba993ff,0x0,0xa2e9359,0x2162,0x2196,0x1af7,0x151f,0x0,0xfbf151d,0x7de09ff13d6,0x6a90ae31307,0x0,0xa911477,0x28db3c567580cfe1508,0x31ce6230bfe13ae,0x2f605d54a4613c6,0xcd2130a,0x56bca1493a5,0x3d7e6d38b6795e427f44fc498112f0,0x14c625803e1e5b24a9e950b,0x25ab47945e30b261549,0x4b2a7c6cdae1992,0xdac96e6,0x277446d088a8a7b94b1,0x451a83e8a1a1357,0xd781755,0x14ce,0x8048f8d9334,0x103a9a40,0x18d8,0x70ccba713bc,0xe81933b,0x4b12683cc141354,0x12b79af8,0x1a1b32e460c0bfc9536,0x378c6170c0d1758,0x2371,0x0,0x360e58609c9937f,0xb011540,0x2198,0x0,0x43a663bca399309,0x41fa53a8a70135c,0xa540fc0196a,0x2a2e,0x7eeccf19756,0x6e34c7f17f4,0x3e7a7610dcd1630,0xa058f3299b4,0x11131a542f9654f8a08935c,0x15dc,0x6608b351418,0x1c4d2f445b9cb6596ba,0x8038c1e1304,0xb63142a,0x9660a651452,0x3768533ca511382,0x1aa7,0xdcd14ae,0x2380,0xcce17f5,0x188f,0x0]

private def pack37 : Array ℕ := #[0x7904ca59374,0xac613d0,0x32225568a6113c6,0xfbc1641,0x34225cccae613d3,0x6d90ab71374,0xee79b612ecc54809cc9342,0xece9d60,0xb8e93a2,0x1356,0x3b625778aa71308,0x13a6,0xa829413,0x5bdca84936b,0x55709e393c6,0x7550b1894c8,0x164a,0xae394df,0x6a84b741344,0x25a035e25c7ca0c9390,0xdc11724,0x5514a6593d9,0x3c546f18d2014d0,0xc6c93d6,0x25aa421a70a4cb51535,0x4a728720e2f194d,0x12c49c12370a60a0a3193ad,0x0,0x9654d08931d,0x4642874cfd81735,0x11b8996d,0x19d1,0x11bea1ae,0xfdd9b48,0xcd71959,0xbdc959c,0x1797,0x5d38ab4953e,0x19b5322660bcbcb1400,0x1641,0x2f445e08b2c9310,0x1326,0x44805e74b0b95fe,0x5d7ca1493c9,0x2968,0xe491ade,0x80a0e3e13e6,0xbb3133c,0x6fdca8e93fb,0xbf095e7,0x0,0x1799,0x356067889e81305,0x180f,0x47bc7de0a1613fe,0x4b6e8eb0a8314ff,0xbe514b1,0x9ed9399,0x47807580e2b1ad5,0x11cfa1eb,0x1d45,0x12b7954d,0x0,0x0]

private def pack38 : Array ℕ := #[0x6d24d9695a6,0x6c38c249335,0x10de94c0,0xe7117a2,0xbf2171e,0xb1893b5,0xde712a8,0xcf29578,0x21e2,0x3f166900afd14a9,0xb251379,0xbfa17cd,0xa620cf71656,0x10ed9d73337860a0b48959d,0x1b17,0x2bb85324a25942e,0x19d0,0x7f0ca3c934b,0xd87159a,0x1318,0x6e0ca14138c,0xba69570,0x1382,0x54a8a829370,0x38826d64cb597aa,0x16392b0654d4a1d1358,0x1db3,0x1d9e,0x377e694cd1496de,0x8900f809d84,0x14ee,0x6e18a9f14b6,0x886cd6f19a730765728a631484,0x1014154a,0x37645dc897792d6,0xa4c1326,0x2007,0xaeb1332,0x1b26,0x40fa59e09f3139d,0x3bde65e8c079645,0x0,0x83fcba7951d,0x1957,0x1f4d3b905d88b8313af,0xfc6942a,0x87aca9b9305,0x6578b9f93a9,0x376066dca7713fc,0xff39d7539225b80ae61506,0x0,0x5ec4ba315a6,0x2924,0xee799092c4a53209ad9302,0xb6a9628,0x2271,0x7184b561438,0xfb214c6,0x784ca8a1410,0x102c9fdf,0xd24956c,0x152c1aa62ea45998ad11379,0xa898dfd9b80,0x3c88771cb56161d]

private def pack39 : Array ℕ := #[0xd2a9354,0x151d284037666238a9d138a,0x501c938ccb41840,0xcdd1494,0x60f4b71958b,0x14111eb1,0x1751,0x1ac7,0x8620d8b94cb,0x0,0x8f08d919539,0x1d98378858a8a3493d7,0x3ee06e48abc943a,0x8920f8216e2,0x5be0b10935d,0x374c6e00ba69412,0x6c8cbb41361,0x80c0b1394ca,0x791cba714e0,0xd7a183b2fa25588a9a9356,0xc859550,0x8644ad9140f,0x1c5635505c00b6f12f4,0xb1195b0,0xc0b9610,0x7de4de1933a,0x312053189fc939d,0x170f,0x0,0xa8e9341,0x58b4a2d9380,0x149614f7,0xdfe99d2,0x4ab08804a1c1305,0x1415,0x12fd,0x4af66804cf29506,0x6d14cc6143f,0x7d38ade13d3,0x1c4436805970b161339,0x2363,0x222c,0x12d3,0x68b0a221414,0x19112e3c525c9ce12e3,0x10d02014,0x2903,0x48d25f74b5794fc,0x17a22c5054c0a83138f,0x7f38fc41a0a,0x0,0x14d8a5c72b8a5318a4d1497,0x2ff6504099b1318,0xedb160c,0x16e4,0x11d79519,0x1b80,0x17ed,0x1e2b,0xbb6930c,0x48926d08cb41457,0x15d5,0x1c13,0xe931434]

private def pack40 : Array ℕ := #[0x9778ca29764,0x192f,0x0,0x361c6594ae2143b,0x478c7380cae1627,0x0,0x9104c8197cd,0x5d34a6a13ac,0x222d35905be4a69140f,0xd0c9766,0x5c60ada95ad,0x7014b811610,0x252b402a5cf8a7092ba,0x3a2a6424aa71375,0x10a094a6,0x8644da299ed,0x46265f14b7b9526,0xa8f10ce9380,0xf9494c9,0x3ef26430c1797fc,0x95f8b1e15ad2a64537ca6593f9,0x14121f85,0x156d,0xb6e1617,0x8d98da2131a,0xee413cb,0x3c966f709ab1355,0x6f28a8d92d8,0xe1612ad,0x1bb02aac4e2899412fd,0x38666710ae013ed,0x1c8a375052a498492e3,0x88f4d0a1367,0x12b81b40,0x13a8,0xd391688,0x1012936e,0xa538d6a95a9,0x29b12eea53189f493d4,0x1863,0x6ea8d59184d,0x62f4a9814a1,0xcdd1641,0x6e00d05191b301859b4b2593b2,0x10df9ab9313458d4a821350,0x25c83b5c6858ba71318,0x98fcebe1429,0xcb417f5,0x7e9cc50969f,0x47607640ca69536,0x15fe,0xba895dd,0x609cb6f96da,0x62e8ba61735,0x0,0x1539,0x147b98ea2c1e55f0a6394c2,0x53649f61326,0xe1f97fa2dfc5b88a6a132b,0x261f,0x90c0af61364,0x11921bac,0x372653289f193b5,0x193a]

private def pack41 : Array ℕ := #[0x294a,0x9640afb1388,0x779ccbd95c4,0x0,0xca2163f,0x4c2e5760ac99562,0x6f3cbda16aa,0x13f9,0x1a38,0x31dc55b49bd934a,0xc6c159c,0x0,0x62f0aa59548,0x1f7d321859f0b1d9355,0x771cb8b9629,0x6460c0a92eb,0x7c0cdd79556,0x3aca709ca7013ed,0x1c8a36126bdccc61411,0x64d0b5095fd,0xb16160d,0xd0792c8,0x69c8c5915da,0x0,0x1414,0xdd71533,0x1f862c645310a0613c2,0x1b59,0x0,0x2d12570ca6d931b,0xeb712ac,0x1d072dc452409c21350,0x8810d2293d4,0xdaa99d0,0x37546e54bbc13e0,0xba314ca,0xde8182d,0x6be8bdc15bf,0x65f4bad13fc,0x14761585,0x19b8,0x94b0f829909,0xc9d1781,0x51ee6188b6d141e,0xe119797,0xef79a4e2ff45d3ca7512b4,0x6db0b5c9557,0x8890b251392,0x1a0b,0x6f5cc1b1537,0x1f952d5c59acabe94a1,0x220742208030bb396dc,0xb70157c,0x178b,0x75f4a4b1365,0xbd8954f,0xa590ae114c8,0x1c782d5455d4ab99381,0x38ae6ae4c7b17f3,0x13031599,0xee3171c,0x6980a01135d,0xb6f140e,0xda09740]

private def pack42 : Array ℕ := #[0xdd719a02f9858ecaaf1504,0x3ce87648bcd13f5,0x8470d861395,0x0,0x533c8898bd71788,0x7170da21a5d,0x0,0xbc99356,0x13c3200e,0x308a5d44aed1508,0x0,0x16b0,0x15b5,0xc7693c2,0x162a,0x231641f85fd4a4c1358,0x4358609cae193a1,0x0,0xd851412,0xf9b1bc5,0x4a687e18e5a960f,0x15da,0xfc91666,0x12bea2293a3c6f40cd6974c,0xeb71a9d,0x10c1a0f4,0x3af471dcac2944e,0xa3fd1b2a011390e6d58cdc1534,0xde1984c,0x3ed654f09ec9381,0xb6e9526,0x1a6f,0x11141634,0x1cac,0x5fe0bdc94c5,0x1285960b,0x10081c3d,0x6a50c931704,0x67f8bb395a1,0x349c4fcc9bc92ef,0x4b72873d07c1a25,0x22243be46968b7794ec,0xee019792fcc57d0aa79500,0x52c860d8bfb933c,0xfdb96c0,0x200c3ba86f68c2114d7,0x1ba830fa5d84b9a93f5,0x0,0x95fcb4013d7,0x7ed0dde1790,0xc591740,0xf089651,0x11b39e74325c5fcca911468,0x21e63b3867f0abc136c,0x60f8bae133b,0x1bf9,0x3e647170b8b16ad2ca0589c9f7130a,0x3f9c7394c7415e2,0xb131335,0x7c3ca8593d5,0x5254a0793da,0x359a5b7cb6813ca,0x0,0x7c58da117ad]

private def pack43 : Array ℕ := #[0x6eacb8015cb,0x1099952b,0x1c13,0x1352,0x69f0d2414e8,0x532a7c6c9e69313,0xedd1bae,0x396a6f60dbf163e,0xc321514,0x10c31949,0x6e88ae5133d,0xd4e99c0,0x0,0x3edc63c8b98959b,0x3c1a67409e993b2,0x1071929f,0x0,0x697cc1a174c,0xdfa97b8,0x0,0x65a8bd813ea,0x2f365870ae31534,0x2990,0x1c3d31fc5e04b6292f2,0x16dd,0x560ca9d13ae,0x9de12ab16dd,0x52d896e4d129803,0x56bca9914c5,0x33585ae89b41322,0xd0214c5,0x0,0x2c80548ca2d131a,0x34f45b04a9d94a2,0x21d0336c5fb0ba4134d,0x111e9984,0x1afc,0xcff94a9,0x7ee0ccc194a,0x101296a2,0x6678bf197db,0x6cfccc4183e,0xa6113c6,0x6790b56948a,0xae194ed,0x93fce0d9626,0x180c,0x430e5f30a4a9306,0x133c,0x1c6e,0x5f6cbd69627,0x1961,0x39e86040ae39542,0x12a91daf34ac6770cb11534,0x140f,0xa540d289826,0x5c68afc13af,0x1dba372e5f10a09131c,0xe6594db,0xd7118392f0856c0a9593bc,0xdf91502,0x1dd63744635ca9b94cb,0xd599a4929ec515898a92c3,0x96b0c57156c29e05380a151313]

private def pack44 : Array ℕ := #[0x1bac,0x1ca0377c5afca62131f,0x9624dc29514,0x11ca17d7,0xba61520,0x10a21b0b,0x12c823713c4e65b4a801429,0x444a7114c8095bf,0x6fa0a9e1534,0x0,0x8de0e0794d4,0x401a68b4b6e94ba,0xbef15d7,0x1114190a,0x0,0xdc714c5,0x13bf,0x2010,0xbfa1376,0xcbb15c0,0x0,0x0,0x14a8989b,0x32f25d7cb6e9380,0x5fdcaac934e,0x0,0xcec93c9,0x2ec25ad4aa39362,0x127a1341,0x1426,0x3ef06c34b7813fe,0x5508a4e9389,0x93fd0c0994b,0x0,0x3ac05ed4a7194d8,0x38526cfca6a93d1,0x0,0x1627,0x0,0x10a99b9d35a86844cdc92bd,0xe8c17ca,0x3ccc7708b5f140f,0xdd49779,0xce5998531785c68b619407,0x199d,0x256c42f07f10dd5192a,0x52c26200bc21561,0x5eccb369502,0x0,0x3b586900cd89334,0x2cd05950b25156c,0x70f4a0993b8,0xe501828,0x1828,0x7918ccd1651,0x16fd,0x58e8b0813d3,0x1e27,0x1fdb,0xbf89761,0xda61422,0x1c0f,0x3b865e64b631359,0xaec9549]

private def pack45 : Array ℕ := #[0x78f8d461571,0x0,0x70a8b7914f5,0xa421416,0x30e85584a6a1359,0x436276d0ba59657,0x3e507398df31aa434245380a6d1336,0x8898b89153e,0xd9f1349,0x6e38c5e9533,0xe88188c,0x10071b9a2a8a51d09eb1326,0x8614c93159e,0x354665d8b52945a,0xfbd9c39,0x8988cc1132d,0x941cfb6988f,0x6588c4593b4,0xeb197f5,0x86050251e58,0x6120b3b93d5,0x18c6,0x6cfcc5a18b3,0x1c40,0x8c9cb1814bd,0xcf81339,0x1c3a30625a70a9712f1,0xb9115be,0xb1e12a5,0x3a005f60bcd13d1,0x6888cfd178c,0x19c82d325684a8513a6,0x12b61424,0xd219502,0x19dc2fc4569caba1338,0xfef97b0,0xdd493b7,0x861cc159407,0xdde17c4,0x7f14ee399a02f565874a5d1413,0xcff1779,0x7dbcf179b52,0xcd214e9,0x1dad2f1a51589b21334,0x0,0xe0b9b3a,0x64dcc7697f1,0x0,0x74e0d8b95c0,0x2223,0x5b54aec92e7,0x12f3,0x6c80d8f13a8,0x4786802cded97aa,0xf1698d3,0x804cb8315a9,0x1ffd,0xe671be6,0x9674d469a32,0x1dfb2d605944a771470,0x1de5317a5fc8bf2163b,0x14a41ab6,0xc3a981a,0x0]

private def pack46 : Array ℕ := #[0x6338b5295cc,0xd0013ff,0x1435,0x10e315c3,0x1fd7,0xf09951d,0x10cb9c53,0xfd713ab,0x76fcc111615,0xdfd9305,0x3d5c6400b5095ac,0x19d3,0x1cd12c145708a831389,0x11879b54,0x1795,0xc529339,0x4ae86ae4a0593aa,0x0,0x294a,0x15ab,0x6b50ca99569,0xadf13d4,0xc6b1707,0xdd493ea,0xc5e1351,0x5c10b3c13a6,0x14ef,0x1552,0x15a7,0x9f593c8,0x30de5fe4b93149b,0x29a1,0x0,0x1580,0xaf093b4,0x4f12647cc81136d,0xf0a1357,0xa5349b4134d,0x0,0x668cbf613e3,0x6ff0cb89569,0x7084df718fc,0xdde1501,0x44466614bc595d4,0x25582eb25964a1713ac,0x6c34d0494cd,0xa5312209717,0x802cc69976d,0xa209331,0x12b5,0xcef14ff,0x16bb,0x10da14b6,0x652ca901509,0x17f22f8c5f0c9f393ca,0x14a42191,0xfce17c5,0x714c98412f1,0x1f313a985f74b2315ab,0x10cc20123ef261c4bc793d2,0x2a3d3c486c64ad69509,0x0,0xe1195c5,0x3f0077e8b2c9650]

private def pack47 : Array ℕ := #[0x14129c0c,0xaeb93d5,0x48ea74a8d059320,0x245f,0x1791,0x12fd,0xd8918f0,0x1953,0x0,0x35f261dc99a9304,0x8898dd49521,0x12ac94a3,0x17f9,0x17e3,0x6ef8ab514c6,0x48725784aeb9338,0x345a5b0caf09546,0x12941f7a384c5c98ae594a1,0x1352,0x1c8437006bc4d0513bf,0x14c4932e,0x23103b127588d071553,0x15c0,0x440c6844cb41518,0x13b8984e,0xf8098992fbc5ef4bc993b4,0x1c25,0x5d44a909300,0x756cb6e15c1,0x63f0ae315a52a7a5448a4213d2,0x44466834a2912c6,0x1539,0xfeb94c4,0x43fc63b0a331325,0x10059d8037986bd4b71139b,0x95a4e10966c,0x76fcd211615,0x14d5,0x19b42b725328a5f9394,0xd04936c,0xc15175a,0xe2d97f2,0x8d6cfbe1529,0x16bf,0xbcb1542,0x130b980e,0xeb21871,0x6f8cb7593f9,0x138c,0x52c288d8bf715f6,0x325e5964a5e9499,0x672cadf94d3,0x0,0x100f196332185e54aeb1576,0x1476,0x13a7,0x0,0x644cae1135e,0xedc95a8,0xd98198731dc5ab0a4013d3,0x6014b16144e,0x6910b7f13aa,0x5e44a649445,0x32305dbca4a1462]

private def pack48 : Array ℕ := #[0x196b2f6e5da4ad59414,0x264b4b5660b0af494e6,0x2635,0x6e0caa3140f,0xacf9551,0x239847268668e1f93f7,0x2474,0x65acb7d132e,0x1d8938a26238c0513d4,0x6b80b1a9336,0x0,0x3c165388a5d945c,0x11b51a39313257c89ed9331,0xf47941d,0x260f,0x73dcdf99899,0xc7e17f8,0x1372,0x8e3cb801661,0x1433,0x15e0,0xa52511c1983,0x59b0a7414dd,0x87b4a8993a9,0x219d,0x10101906,0x12c5,0x14a619a8,0x6f34ad413b3,0x70e8a629381,0x0,0x13fc,0x257b3c1a66d4c039395,0x6888b851644,0x65e8c21175a,0xb6c953f,0x236338806fd4d7f1766,0x7d2cd6619402e0653c8a1613d0,0xaa1137b,0x1f31,0x1ae0333e6398b4d954e,0x74ccc5a17282dd65624a7594d4,0x11e41895,0x90e4b7b94db,0x3b266320a4e1483,0xda214d3,0x31ac5c08b789470,0x5eb0b1d14df,0x12b8,0x53aa59b0aa51468,0x9540b5f14ea,0xf0817b72b805650a111333,0x0,0x9ef4bde9442,0x155c,0x1bf82dfc567c9d41373,0x47305ea8a8f9446,0xfd495a5,0x6d34ad49344,0x3b3e57f0a731467,0x1f863c1e7140c509307,0xec8991f,0x0,0x1b41356c5e20a8413e4]

private def pack49 : Array ℕ := #[0x7e34eb71bf733b06090bea95db,0x83d0e1118d9,0x15e5,0xb1a9570,0xfe01d7539be5b04b0615bd,0x13251e0b34145b04b2092d6,0x2e3259d0ab013cd,0x9548e12941d,0xed415fe,0x6fccb6e1429,0xa809348,0x1a0d,0xa848d389906,0x14c4,0xcd41499,0x6938a321379,0x9fe8c2c963c,0x60dca9092a5,0x1b5c,0x29e434aa60d8a501477,0x2509,0x294a42506108beb9309,0x8448b6c950f,0x13e6183d,0x8bc4a93950a,0x150495bf,0x12aa9b7e,0x0,0x1792,0xa6193f895bd,0x0,0x13d0,0x1663,0x36a05d74a3813a5,0x41d862bcbca9715,0x25542f7e53bca7393ad,0x2b4c5528a259397,0x1530,0x1937,0xdba95a7,0xc9397da,0x1318,0x260f,0x23ae,0x12a815c2,0x539c9e69333,0x96acdd718e9,0xd9c9560,0x23ad2e144e5c9b8931a,0xa908bec9717,0x11c996d1,0x6bf4c121348,0x1b4d,0xa0a8ae094ff,0x6d64aa49490,0x64c8c7f160c,0x1ae2,0x16a9,0xbea9731,0xddb971a,0x66b0c8718ca,0x0,0x2b7a5464a71947f,0x2a12528e7890dd717b1]

private def pack50 : Array ℕ := #[0x16e3,0x384666f8a641401,0x13eb,0x13fd1c0c,0xfec15ca,0xd05984a,0x84c0dc116e1,0x0,0xee01616,0x1c5f,0xf8c196a,0xe9d9c37,0x0,0x36fc691cc2a9456,0xd8493c5,0x12111b23,0x0,0xa3a8dbd963d,0xa8213d0,0xde3140d,0x8474a43129c,0x62bcb7f96e5,0x0,0xb7e95bd,0x18f2,0x424e5e98a7394be,0xbed94ca,0xb8113a5,0xbc99676,0x6770ac712a6,0xb3615a6,0xdc214ea,0x70e4aa71333,0xe9597c4,0x66a4b6293fb,0x1e0c32d860b0a9594d6,0x3ff05f3c9e51336,0xa4293e3,0x2569,0xdfa16142a6e54c89d61313,0x7780eeb9636,0x783cb2b1490,0x1514,0xe10131a,0x6efcba616bd,0x1bf7,0x6524c07951b,0x2583341066b0c7017f9,0xa9a1332,0x1a10,0xa8a0cfd1482,0x1c3c2dba5938ab01346,0xdb397ee,0x2228376e5fe0ab9955f,0x281043665f88ae014fd,0x1f5b378663cca629348,0xf9495d6,0xa51d0081347,0xfcd9da2,0x3e7a5f4cbcc13fd,0xeb41c3b,0xde19859,0x107619d4,0xc081580]

private def pack51 : Array ℕ := #[0x3a466e50c6d97f7,0x335663c8b631641,0x2231352e5ef0b9493c6,0x74e8afc15a0,0xd8598ff31565b0ca50931f,0x386e62dca821400,0x8064bc81511,0x0,0xbd79562,0x757cca293e5,0x12a895bd,0x0,0x3f28565c9b8934a,0x3b4a6000b139598,0x12fc13a5,0x90e8c819740,0x25543af85748ad81352,0xad3140f,0xdf29a2c,0x1528,0x16fc,0x10c19700,0x16f5,0x2b0451289b99348,0x5f58b9994e4,0x7daccd897be2e0c5b58a741498,0x112016d4,0x168d,0x36725d3cb3995be,0xb9e16e82ba0569cad314ee,0x40506044bec94bc,0xa4e9475,0xa9b945b,0xecc199b31365490a6813b8,0x5ab0afc95c1,0x1e0d39e05b8097c92ef,0x15b9,0xe10180f,0x0,0x6fd4d6c14c8,0x1e3e,0x1a082d1458f4a7e94f7,0x11d893c5,0xf249a44,0x14a394d4,0xcf29472,0xdd899cf,0x48b475a0e18982c,0x7340c7394db,0x6e38cfe1732,0x6664c07149a,0x0,0x357064b8c791749,0xdca9a0f32ec5e64af015d7,0xc1093bc,0x1f9c,0xb8212ee,0x65f4c7397f72fbc56049df92c9,0x7320cd49609,0x8784ec215da,0x88c4f39172a,0x47687970b1515c6,0x25d5447a6cfcd581729,0x295a4b467f24e2816fd]

private def pack52 : Array ℕ := #[0x201933826270bc81512,0x657cae91412,0x96dd1dea025,0x11c5a0602b60561ca9714e5,0x0,0x13ba,0x473e7dccbd8143f,0xc0013f6,0x15bb,0x8444f1b180c,0x25523ab656c4a25142a,0x8084f9f9f25,0x0,0x3df27828dc59407,0x2610,0x3c127434bc3165f,0x0,0x37e45a80a0712e5,0x12c714ba,0x6710c7f1489,0x13b8,0x1488,0x2ec45d60b3a1365,0x47ec5f4ca5b927d,0x7080c5617d7,0x112f9505,0x6e88cea145c,0x0,0x6820bbe95bf,0x10239d6f,0x67b4c7517bc,0x1dad,0x1813,0xdab977a,0x8354ebf17d5,0x295c436670e0dca92f6,0x31f460b8b9915fb,0xcc51562,0x6bbca4613c6,0x1f9b,0x16bd,0x1c3b,0x0,0x1c33,0x0,0x16ea,0x4c606d08b4b12b1,0x686cb321339,0xe5b935a,0x54566790a69131f,0xb3c12cd,0xc761790,0x4a9e6a7ccaf97b6,0xa04ca7492eb,0x15c6,0x137b,0x1dac,0x16fd,0xa2b1452,0x1fa8,0x1b94,0x3f7c68d8b5f94e5,0x2021,0x1d903afc6ea4dcb9a2c]

private def pack53 : Array ℕ := #[0xf389943,0x7698c0f15fc,0x23fe3c125f50bc3165f,0xdb3158a,0x545c5cacaac14e2,0xed19808,0x49e463bcbd195bc,0x1e0a37186230ab61372,0xa0589a012ca,0x3a4a6e2cb7a15f0,0x14b7,0xdf91354,0x1782,0x0,0x37ea69c0cc813ae,0x70d4c7713e3,0x7d9cb61156a,0x23d5,0x96e4dcd1858,0x1a1d,0x1d4f2eee5694a7513ac,0x0,0x25cc49068e84cd49933,0x1748,0x7ee8c75155f,0x16c1,0x7de0c051354,0xe061759,0x7688ba395f8,0xeee19df,0xeb015f2,0x6520ba71541,0x1807,0x6f10c9717c7,0x107696bd,0x38725cc0a9b1417,0x32ce57bca741401,0xf1b145e,0xbc816df,0xdac9893,0x13e0,0x4f549e51318,0x5e94a63937b,0xed61c75,0x6d8cb7e94fa,0x6cc4d20180d,0x254f,0x86f0dd61b94,0x368a53949ed9372,0x65c0c1415f5,0x14ca,0x0,0xa1a93f6,0x64acbce13a4,0x60309ef12b2,0x1338,0xca11750,0x46685c4ca7194b3,0x7828afa14bf,0xd7897bc,0x219c312a5f50a9c12c1,0x0,0x1ea137e466f4cb396dc,0x3eb86020b8816e1]

private def pack54 : Array ℕ := #[0x652cb1495bc,0x25d4,0x8434bd2967a,0xfb39d442be05668a7c14c9,0x50449a09314,0x0,0x1111a194,0xea795a5,0x12101bf6,0x920d0ff18ec,0x200b,0x12fd,0x0,0x7874e1b16d4,0x3e0c56e49f693c6,0x6c94ca21898,0x4b567f50d879392,0xe0297f2,0x73b8c8197a4,0x1807,0xede1612,0x132ca26f,0x6680ac614a3,0xaf7956e,0x63e0c4b938c,0x102b962b,0x0,0x8f24c8e9356,0x35d25b80b6b1350,0x11191413,0x110e1dc2,0xdec994c,0xc1f164c,0x254f3b026738c4995c2,0x2286375457b4aa6940c,0x9070b8915d7,0xcb81434,0x31b05ed8ba693aa,0x40dc662099d1335,0xa7d1416,0xfd415ab,0x5b00a9b1535,0x43ec82a4ed51770,0xa4012b6,0x3b20538c9ef93c0,0x30aa5e809d5130c,0x874cae593e6,0x18d02fa856c49c712c1,0x13de,0x787cda09588,0x7eec9f513b3,0x21dd3ede5ae0ade1331,0x95890d59d84,0x380e5724ada14a4,0x111318eb,0x21bf3f8a755ccae15ad,0xfc9932e,0x6084bd11384,0x10071992,0x1fa734e05f50a709473,0x860cc77132e,0xb0492f1,0x33aa6350a149341,0xc2c13cd]

private def pack55 : Array ℕ := #[0x29ae368e6cb4b5f134d,0x5fd4a8e9349,0x2fce5ef4b5e1317,0x14a61fd4,0x13cb1915,0x946c9959305,0x2d825768ae7947c,0x25f63b7870d8bbe9612,0x9964ae61506,0x11819e1f,0x477c6d0cbad13c2,0xab2936a,0x13db,0x570ca5a140c,0x23c936345d84b871542,0x11381a56,0x52aa7a4cd1214e3,0xb7593a4,0x65dcaa494f6,0x8160d921a38,0x1742,0x82c4b7914d3,0x5d7cba59382,0x1986,0x9590ba6952a,0xa6d133a,0x12cf983f,0x243631585fd0b94136f,0x54d4a3493a6,0x8014c0493c9,0x19f5,0x12c9,0x0,0x446277b4b2195f1,0x12f917dd,0x6030a731336,0x2088,0xc5f97ba,0xbf495ec,0xafa157b,0xa590b2c15cb,0x426c5d38b5395a2,0xaeb95d1,0x58d4a7b1363,0x5394a2013b3,0xcda141e,0xab213bf,0x1c252c7856d0a0e932e,0xdd813bf,0x32b05e70ae01429,0x37566498b1f130d,0x7f70d069424,0x33306618bcf93b5,0x32745770a7094ab,0x63b0bb29426,0x7710b0d13bb,0xd74976e,0x1293,0x386c66accd51465,0x0,0xe171494,0x1737,0x23d132505e4ca4b12fc,0x1894]

private def pack56 : Array ℕ := #[0xd0b16bf,0x138a,0x0,0xbc8175c,0x1420,0x625cafc93ee,0x43ec691ccc89943,0x10e097a2,0x5d54b7d9402,0x29054b2878dc9f0935f,0x14aa982f2f2a5de4a6814c6,0x7ea4dd695b1,0x29612bc454f4a149350,0x12cf9c49,0x121b12b8,0x7f00dc0154d,0x1361,0x134f,0xcf213b1,0x3b5065a0aff1335,0x1c3d,0x29ce503c9c2132d,0x5f30a9b1318,0x1286979e,0xd1297ba,0x1b70,0x130619ca,0x117aa0d3328a6480bca9398,0x426c6d34ad1149b,0xee2980a,0x0,0x5c20ac09336,0x6d50cda18e9,0x6eb4af91431,0x0,0x6b8cd1d1369,0xee2179c,0x1846,0x0,0x14c198cb,0x2467,0x1e572eca58b8a8d9358,0x5af0a8293bb,0x13f9,0x1561,0x0,0x40f87f04ca41798,0xbd694fa,0x3b9074109e21349,0x1da438966664a4e9496,0x3b526230bf595ff,0xd5492e4,0x1bb0,0x6f78bc0938d,0x10679c2e32ba574caac94df,0x1947,0xfe91c3a,0x8894fd019c6,0x342c5d149e81341,0x7670d17931a,0x1fb43b746888b2f9301,0x12d3a00d3b106974c97976f,0x121f1454,0xc4a9817]

private def pack57 : Array ℕ := #[0x7670cb81943,0x1717,0xcb3181d,0x6c38caa1702,0x17f42eb05530a501354,0xd0f193c,0x1fd1,0x63d8c6898072e785738a7513ac,0x5f08a079333,0xc03141c,0xedc960f,0x42d46a68af794c7,0xd3415aa,0x1306149f,0x0,0xd3e1882,0x30a05d38b859525,0x3c1e77ccbcf1401,0x2227,0x1c5c33946190bd514e2,0x8f4cb5e94f3,0x1bf7,0x401e6624a4d9433,0x6910bd9137f,0xa7b1404,0xbd514e5,0x12111bda31d24d5498d92f8,0xcc6964e,0x6b48bbd94c2,0x2071376e6ec0bfb1592,0x1e18,0xbba9387,0x12aa,0x23b340f86ef8ccc149e,0x70009d41380,0x0,0x5e98b5e1396,0x16ce,0x0,0x263d,0x5c68b78958e,0x33186574c4916db,0x877ccf193d3,0x11d592f6,0x5520a81143e,0x65b8ba2951a,0x107497cc,0x2d0456689fe9301,0x2cd84f7099812e3,0x1d8b,0xade932b,0x1410,0x17ba,0x303a5ad4acc13a5,0xf1393a5,0xce199bb,0x9550d0f1336,0x24232b4c50d4a14936d,0x848ce07995c,0xc1a97a3,0x1dfb328a6018b23136e,0x9850a559482,0x1f0b,0x0]

private def pack58 : Array ℕ := #[0x0,0x33e666ecc039609,0x0,0x5e9cb91141d,0x0,0x4aba6a6caf793f1,0x17d9,0xbb1958f,0xaf9128f,0x5aecae6134a,0xcb2170b2b8256d8a45943a,0xee91353,0xfdb1717,0x63a4a519355,0x5d30b1014f3,0x17b6,0xf401d9e29fe52d09fe1330,0x2433410851b8a061380,0x66dca6f9408,0xbf114e3,0x14a39483,0x7ee0b0493c5,0x6670bcf9590,0x3b905af0ae51431,0xf0c1a7b,0x25f83d487680b7c95f6,0x7890ab693c2,0x549a6ec0bdb951f,0x1c0035d465ccc319483,0x12b614e1,0x381865109ab1355,0x141a9a7e2b3e55dca1f1309,0x31f85d6cb451545,0x473489510749556,0xe6415c0,0x299331246198aac935f,0x4462651ca39132d,0x203c,0x6ac0ab013a8,0x5ce4a971341,0xa8b511c2019,0xddc95a9,0x43ee7ee8b679542,0x5fc4a90936d,0x281540407520c1196f0,0x0,0xed115f8,0x18002bb256c8a35136e,0x14d51b30,0x0,0x1512933f,0x35706640c039681,0x33e6601ca4e1493,0x1e46,0x280d3e8073f0dcc9758,0x7398cd518a0,0x25f9313c57bc9cc1364,0x70b8cac9385,0x1ae435145d8caea149f,0x42346b38b27960a,0x147b9b0a,0x7ef4cb2174129c050e89b0935d,0x9434c3913bc,0x9574a1b93f2]

private def pack59 : Array ℕ := #[0x7080dc89aaf,0x25693b4a5d30afd9312,0xf0e95f3,0xf401cc0,0x52946820c7f1897,0x0,0xfde1939,0x6aa0c0d17d0,0x0,0xbbe139f,0x22173b486744afd1472,0xb011366,0x108a9792,0x2fc4572cab213c2,0x3d186630bdc96d1,0x1fb838d85fb8ae91483,0x26093dfa5c34abd139d,0x41e270ecb5a95ca,0xce69454,0x3b406950afb15d6,0x14f5,0x1dc6,0x6248bda9314,0x1453,0x6ba0b759646,0x13a5,0x1281,0xbc8177e,0x4b16720cc6814d3,0x14ca1e19,0x7110ca2936d,0x1376,0x947920d1a6b,0x0,0x0,0x13a0,0x11831aa6,0xce8190c,0xd5c1981,0x13f3,0x150a1bd0331c5d30a901369,0x314a5ee0a771317,0xc5018102fb85e78bb59657,0xd76181c,0x4ff866e0a9a1502,0x41aa6f68cb613d2,0x1ba82f0257e0ac3143f,0xb6e9604,0x708cb1b9450,0x6ef0ce11754,0x21b3332056409bb9316,0xaad94c5,0x682ca4e941f,0x9070cd2192e,0x714cdc014c8,0xbf9956e29c050949a19340,0x0,0x1939,0x73ecbe81544,0x4d6899a9312,0xa6c93ee,0x96e8ce893ca,0x1ae3,0xf8c17a0]

private def pack60 : Array ℕ := #[0x0,0x8e88bdc9341,0x0,0x3a005d00ac4147a,0x1dbb,0x0,0xcd313d4,0x0,0x907cee31942,0x3fa271b4b139453,0xc481421,0xed19793,0x20d6,0xedc9a55314e583ca1a940f,0x0,0x1aae,0x15df,0x120f1383,0xcf017a3,0x0,0x6004b7e9337,0x12831e33,0x5f20b14958b,0xdfa1a02,0x3b067110a72947c,0x8bb8d6713ae,0x241a38a063949ad92d6,0x36de65d8bf517a2,0x16da,0x437662d8add1358,0xd42949a,0x25f039805d78af5958a,0x14c2,0x0,0x7828ebd9576,0x36666aa0ba4966b,0x8398bee979e,0xadf94d3,0x1bf2,0xa989453,0x1586,0x32824f089d392bb,0x5f60a701425,0xf6c147f,0x219236ac572cad41349,0x7ee4cec967b,0x8650cbc938b,0x13ee,0xbb0143d,0x11201e563b425f04afb954d,0xbb0936b,0x1fbc,0x97c8aa4147e,0x38e470f8b4f132b,0x2ef857ecae194e0,0x7690afd1504,0xee713af,0x19a6,0xd9f9564,0x1320,0x2d5a58bca82136b,0x2e1a56d4a79947a,0xf3695c1,0x0]

private def pack61 : Array ℕ := #[0x5db4a4a93ce,0x377c53d49ce9334,0x21c838aa6508ab793a9,0x21b2,0xb8013be,0x6698ae395aa,0x7c54bde1357,0x14a4a5f5,0xf1994e8,0x953ccde9387,0x1dba,0x0,0x0,0x3dce5e94ba69683,0xdd11aac,0x218c,0x12fa13bf,0x7c28a359457,0x1e0d,0xf8619d7,0x2433,0x73c8d681401,0x37ea6cccabc9500,0x31a05f50ba29657,0x4b3675a8a4d13de,0x12f81313,0x14bb,0x5ae0ade143f,0xdec93e5,0xba51437,0x5f04bdb92a3,0x1316,0x294b,0x6540a9914f5,0xf32159f,0x10ee9364,0x224038686748c77145a,0x96c8bde9738,0x6080a5e9341,0x0,0xd3c9a1c337c5ee8b601598,0xcd715fb,0x2e0258209a412a5,0xfa29e5736906410bd09360,0x31dc5e98ad914a8,0xfdd14a6,0xd6696c1,0x1c3f2dd85a48a29936b,0x6b30b6b1329,0x49fe7688c7b95f8,0x12a9136b,0x10e820cd384460dca3d13ce,0x1334,0x1ff632845e64b5b96b6,0x119d2186,0x3f706828b0f9493,0x906cf1d98c8,0x25523e2a7778b1a149f,0x0,0x6ea4b651541,0x5ac0b2393d8,0x17cd,0x483c8764bcf949c,0x1784]

private def pack62 : Array ℕ := #[0x19ce,0x9d09352,0xbcf9456,0x39526a50aca156c,0x17b6,0xcc91314,0x10e39587,0x779cd4897d7,0x419e6dbccaa97a2,0x1906,0x0,0x379e6030adf949a,0xe12158a,0x258f2e685bc0af71367,0x1792,0x15f4,0x6830ae59386,0x8ddca6c13d6,0x259c,0x130496d9,0x12b09e1f3b8e575cae913b3,0x109316d6,0xac89354,0x7edcd3715b4,0x2349375e6b44c0a93ba,0xf871314,0x2586,0x8348ecf9a792d8057d4add947b,0x62e4b3395fd,0x0,0x8db8edf94ad,0x52a09d31373,0x1821,0xa3f1350,0x70d8dd39613,0x894c9c49292,0x41a2664cb04933c,0x217b,0x0,0x101d9794,0x1ae6,0x430c7d68a521357,0x63e4c539536,0x43186b50c7b9788,0xf959957,0x20cd3a84640cc4b9598,0x6088b709541,0x14bc1b37320662f0a3313d8,0x1824,0xe41199f,0x52aa96fd0e11356,0xf1016eb,0xd90167a2c184ea09d09309,0x16ca,0x295c474e87ccfd515b1,0x97c4b6b1507,0x241c321052bca3d9314,0x0,0x18a0,0x56b89a912ef,0xcd19297,0x4be859c8b281529,0x1c99,0x1498]

private def pack63 : Array ℕ := #[0x4b1e9160cd5932e,0x0,0x888cbd014af,0xe609311,0x8ddcb111603,0x1381,0x802cbd31588,0x35525dd0b7f93ab,0x1925,0xdec9409,0x10871be62fb85e20b23958e,0x3c606a04aae14e7,0x17b4,0x662cbf91737,0x7bd8d1d97052dac5710ab813d2,0x19b5,0x9d51399,0x3f6e5f14b8c951f,0x70e4c5798152df05510a7694be,0xc50979d,0x76b8c641821,0xf061d9f2bea56b4a8092b4,0xafe932c,0x1983,0x372c5ac0b04927a,0x431c6fd0a8b13a6,0x0,0x7144d73147c,0x0,0x12fe,0x385c5564aa69549,0x68e4a9d93e0,0x6b80b8093da,0x17b6,0x2419386a6858b401341,0x3b387384a5c1323,0x66dca7493a9,0x0,0x6874cc39369,0x8398d649681,0x2f3e59e8b27931c,0x21f3,0x0,0x720cb319469,0xbce9437,0x0,0xf0715ae,0x3086582ca63144b,0x2100327a5940ac29529,0x0,0xdfb158d,0x4b4a6140b159577,0x8ef0c5017b9,0x6c5c9ba936b,0x436262b0be09375,0x97c91c69dd033745944aba135f,0xedd1381,0x179e,0x1f99,0x363a5e889e2135c,0x12a896ff,0x5ee0bd29311,0x5d00af113d6,0x13171551]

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

private def marked (d : ℕ) : Bool := containsQuot (d/4096+1) 9 (packAt (d%4096))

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

private def upperSums : List ℕ := [53005902, 57426983, 51123553, 56770874, 50467444, 57692924, 56680536, 54713545, 48410115, 57248140, 56245007, 55232619, 53265628, 46962198, 57581281, 55497472, 54485084, 52518093, 46214663, 42232151, 57636140, 55669149, 49365719, 56980031, 55013040, 48709610, 57685758, 56938223, 55935090, 54922702, 52955711, 46652281, 57457297, 55490306, 56570982, 54487173, 53474785, 51507794, 45204364, 55823447, 53739638, 52727250, 50760259, 44456829, 40474317, 57860738, 57113203, 56110070, 55097682, 53130691, 46827261, 57770400, 55803409, 57022865, 55055874, 56136550, 54052741, 53040353, 51073362, 44769932, 56587336, 55574948, 53607957, 54688633, 52604824, 51592436, 49625445, 43322015, 53941098, 51857289, 50844901, 48877910, 42574480, 38591968, 57114291, 55147300, 57379144, 56366756, 54399765, 55480441, 53396632, 52384244, 50417253, 44113823, 55931227, 54918839, 52951848, 54032524, 51948715, 50936327, 48969336, 42665906, 53284989, 51201180, 50188792, 48221801, 41918371, 37935859, 55957707, 53873898, 52861510, 50894519, 51975195, 49891386, 48878998, 46912007, 40608577, 51227660, 49143851, 48131463, 46164472, 39861042, 35878530, 57719633, 49779743, 47695934, 46683546, 44716555, 38413125, 34430613, 33683078]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 57908945 := by decide +kernel

private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u) || marked (q-156659319-u))

private def pts0 : List ℕ := [233894097, 233905680, 233922515]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear0 : pts0.all clearQ=true := by decide +kernel

private def pts1 : List ℕ := [233928217, 233979777, 233990557]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear1 : pts1.all clearQ=true := by decide +kernel

private def pts2 : List ℕ := [233992348, 233998195, 234032525]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear2 : pts2.all clearQ=true := by decide +kernel

private def pts3 : List ℕ := [234043204, 234043255, 234044360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear3 : pts3.all clearQ=true := by decide +kernel

private def pts4 : List ℕ := [234046141, 234076071, 234092282]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear4 : pts4.all clearQ=true := by decide +kernel

private def pts5 : List ℕ := [234101525, 234205486, 234227392]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear5 : pts5.all clearQ=true := by decide +kernel

private def pts6 : List ℕ := [234260203, 234266960, 234371467]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear6 : pts6.all clearQ=true := by decide +kernel

private def pts7 : List ℕ := [234371525, 234371576, 234372000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear7 : pts7.all clearQ=true := by decide +kernel

private def pts8 : List ℕ := [234372572, 234375305, 234375363]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear8 : pts8.all clearQ=true := by decide +kernel

private def pts9 : List ℕ := [234379553, 234380371, 234383180]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear9 : pts9.all clearQ=true := by decide +kernel

private def pts10 : List ℕ := [234383518, 234383713, 234384336]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear10 : pts10.all clearQ=true := by decide +kernel

private def pts11 : List ℕ := [234388588, 234391738, 234391847]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear11 : pts11.all clearQ=true := by decide +kernel

private def pts12 : List ℕ := [234392271, 234395825, 234399537]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear12 : pts12.all clearQ=true := by decide +kernel

private def pts13 : List ℕ := [234407480, 234407939, 234412066]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear13 : pts13.all clearQ=true := by decide +kernel

private def pts14 : List ℕ := [234418518, 234429148, 234429206]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear14 : pts14.all clearQ=true := by decide +kernel

private def pts15 : List ℕ := [234429630, 234449419, 234455369]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear15 : pts15.all clearQ=true := by decide +kernel

private def pts16 : List ℕ := [234455420, 234457647, 234458306]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear16 : pts16.all clearQ=true := by decide +kernel

private def pts17 : List ℕ := [234464229, 234477626, 234477821]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear17 : pts17.all clearQ=true := by decide +kernel

private def pts18 : List ℕ := [234478360, 234489732, 234489783]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear18 : pts18.all clearQ=true := by decide +kernel

private def pts19 : List ℕ := [234490612, 234501496, 234501588]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear19 : pts19.all clearQ=true := by decide +kernel

private def pts20 : List ℕ := [234505848, 234522599, 234533807]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear20 : pts20.all clearQ=true := by decide +kernel

private def pts21 : List ℕ := [234534231, 234536635, 234545583]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear21 : pts21.all clearQ=true := by decide +kernel

private def pts22 : List ℕ := [234557998, 234566565, 234569149]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear22 : pts22.all clearQ=true := by decide +kernel

private def pts23 : List ℕ := [234569258, 234570305, 234572987]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear23 : pts23.all clearQ=true := by decide +kernel

private def pts24 : List ℕ := [234617651, 234618558, 234626830]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear24 : pts24.all clearQ=true := by decide +kernel

private def pts25 : List ℕ := [234629481, 234631353, 234636952]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear25 : pts25.all clearQ=true := by decide +kernel

private def pts26 : List ℕ := [234652014, 234657132, 234683311]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear26 : pts26.all clearQ=true := by decide +kernel

private def pts27 : List ℕ := [234687465, 234690513, 234697624]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear27 : pts27.all clearQ=true := by decide +kernel

private def pts28 : List ℕ := [234741434, 234743215, 234747243]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear28 : pts28.all clearQ=true := by decide +kernel

private def pts29 : List ℕ := [234777532, 234804991, 234805042]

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
    change d≤44462645
    change q≤156659319+78145723 at limit
    omega
  have dm : d∈sums [16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] rank := by
    rw [← downWeights,sums_eq]
    exact List.mem_map.mpr ⟨l,hl,rfl⟩
  have um : u∈sums upper rank := by
    rw [upper,sums_eq]
    exact List.mem_map.mpr ⟨h,hh,rfl⟩
  have candidate : u∈upperSums := by
    rw [upper_correct]
    exact (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by change u<57908945; change q≤156659319+78145723 at limit; omega,um⟩
  have absent := List.all_eq_true.mp (List.all_eq_true.mp none q hq) u candidate
  change (decide (q<156659319+u) || marked (q-156659319-u))=true at absent
  have nsmall : ¬ q<156659319+u := by omega
  have equality : q-156659319-u=d := by omega
  have present : marked d=false := negative0 d dm scope
  rw [equality,decide_eq_false nsmall,present] at absent
  simp only [Bool.false_or,Bool.not_true] at absent
  exact Bool.noConfusion absent


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := RankAbsence.answer
