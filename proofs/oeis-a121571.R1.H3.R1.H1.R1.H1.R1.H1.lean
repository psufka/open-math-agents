import OMAReductions.R_oeis_a121571_R1_H3_R1_H1_R1_H1_R1
import Mathlib.Tactic
import Mathlib.Tactic.Eval
import Mathlib.Data.Nat.Bitwise

namespace FourthQuotientCount
open Finset

def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
  ∃ s ⊆ P, s.card = k ∧ ∑ i ∈ s, w i = q

theorem sum_scale (P : Finset ℕ) (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∑ p ∈ P, p^4) = 240*(∑ p ∈ P, p^4/240)+P.card := by
  calc
    _ = ∑ p ∈ P, (240*(p^4/240)+1) := Finset.sum_congr rfl ok
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

theorem reflect_sum {P : Finset ℕ} {k q : ℕ} (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∃ s ⊆ P, s.card = k ∧ (∑ p ∈ s, p^4) = 240*q+k) ↔ Reach (fun p => p^4/240) P k q := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    have t := sum_scale s (fun p h => ok p (hs h))
    refine ⟨s,hs,hk,?_⟩
    change (∑ p ∈ s, p^4/240) = q
    omega
  · rintro ⟨s,hs,hk,hw⟩
    have t := sum_scale s (fun p h => ok p (hs h))
    change (∑ p ∈ s,p^4/240) = q at hw
    exact ⟨s,hs,hk,by omega⟩

theorem reach_step {w : ℕ → ℕ} {P : Finset ℕ} {p k q : ℕ} (fresh : p ∉ P) :
    Reach w (insert p P) (k+1) q ↔ Reach w P (k+1) q ∨ (w p ≤ q ∧ Reach w P k (q-w p)) := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    by_cases hp : p ∈ s
    · right
      have wt := Finset.add_sum_erase s w hp
      constructor
      · omega
      · refine ⟨s.erase p, ?_, ?_, ?_⟩
        · intro i hi
          obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
          exact (Finset.mem_insert.mp (hs mem)).resolve_left ne
        · rw [Finset.card_erase_of_mem hp,hk]; omega
        · omega
    · left
      refine ⟨s, ?_, hk, hw⟩
      intro i hi
      rcases Finset.mem_insert.mp (hs hi) with eq | mem
      · exact (hp (eq ▸ hi)).elim
      · exact mem
  · rintro (⟨s,hs,hk,hw⟩ | ⟨le,s,hs,hk,hw⟩)
    · exact ⟨s, hs.trans (Finset.subset_insert _ _), hk, hw⟩
    · have no : p ∉ s := fun h => fresh (hs h)
      refine ⟨insert p s, Finset.insert_subset_insert p hs, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem no,hk]
      · rw [Finset.sum_insert no,hw]; omega

theorem empty_card {w : ℕ → ℕ} {P : Finset ℕ} {q : ℕ} : Reach w P 0 q ↔ q=0 := by
  constructor
  · rintro ⟨s,_,hk,hw⟩
    have hz : s=∅ := Finset.card_eq_zero.mp hk
    simpa [hz] using hw.symm
  · rintro rfl
    exact ⟨∅, by simp, by simp, by simp⟩

end FourthQuotientCount
namespace FourthQuotientCount
open Finset

def fullMask (v lo hi : ℕ) : Bool := decide ((v >>> lo) % (1 <<< (hi+1-lo)) = (1 <<< (hi+1-lo))-1)

theorem fullMask_sound {v lo hi : ℕ} (check : fullMask v lo hi = true) :
    ∀ q, lo ≤ q → q ≤ hi → v.testBit q = true := by
  intro q h₁ h₂
  have m := of_decide_eq_true check
  simp only [Nat.one_shiftLeft] at m
  have bit := congrArg (fun x : ℕ => x.testBit (q-lo)) m
  have lt : q-lo < hi+1-lo := by omega
  have eq : lo+(q-lo)=q := by omega
  simpa [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,lt,eq] using bit

end FourthQuotientCount
namespace FourthQuotientCount.DAG
open Finset

structure Band where
  n : ℕ
  k : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def empty : Band := ⟨0,0,1,0⟩

def Good (w : ℕ → ℕ) (b : Band) : Prop :=
  ∀ q, b.lo ≤ q → q ≤ b.hi → Reach w (range b.n) b.k q

theorem empty_good (w : ℕ → ℕ) : Good w empty := by
  intro q lhs rhs
  change 1 ≤ q at lhs
  change q ≤ 0 at rhs
  omega

def move (w : ℕ → ℕ) (b : Band) (n : ℕ) : Band :=
  if b.n < n then ⟨n,b.k+1,b.lo+w (n-1),b.hi+w (n-1)⟩ else empty

theorem move_good {w : ℕ → ℕ} {b : Band} (h : Good w b) (n : ℕ) : Good w (move w b n) := by
  unfold move
  split
  · rename_i ht
    intro q hq htop
    change b.lo+w (n-1) ≤ q at hq
    change q ≤ b.hi+w (n-1) at htop
    change Reach w (range n) (b.k+1) q
    obtain ⟨s,sub,card,sum⟩ := h (q-w (n-1)) (by omega) (by omega)
    have no : n-1 ∉ s := fun hp => by have := Finset.mem_range.mp (sub hp); omega
    refine ⟨insert (n-1) s, ?_, by rw [Finset.card_insert_of_notMem no,card], ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with eq | old
      · exact Finset.mem_range.mpr (by omega)
      · apply Finset.mem_range.mpr
        have := Finset.mem_range.mp (sub old)
        omega
    · rw [Finset.sum_insert no,sum]; omega
  · exact empty_good w

def flip (w : ℕ → ℕ) (b : Band) : Band :=
  let total := ∑ i ∈ range b.n, w i
  if b.lo ≤ b.hi ∧ b.hi ≤ total then ⟨b.n,b.n-b.k,total-b.hi,total-b.lo⟩ else empty

theorem flip_good {w : ℕ → ℕ} {b : Band} (h : Good w b) : Good w (flip w b) := by
  dsimp only [flip]
  split
  · rename_i ok
    intro q hq htop
    let total := ∑ i ∈ range b.n, w i
    change total-b.hi ≤ q at hq
    change q ≤ total-b.lo at htop
    change b.lo ≤ b.hi ∧ b.hi ≤ total at ok
    obtain ⟨s,sub,card,wt⟩ := h (total-q) (by omega) (by omega)
    have hs := Finset.sum_sdiff (f := w) sub
    change (∑ i ∈ range b.n \ s, w i) + (∑ i ∈ s, w i) = total at hs
    refine ⟨range b.n \ s, Finset.sdiff_subset, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset sub,Finset.card_range,card]
    · omega
  · exact empty_good w

def join (a b : Band) : Band :=
  if a.k=b.k ∧ a.lo≤a.hi ∧ b.lo≤b.hi ∧ a.lo≤b.hi+1 ∧ b.lo≤a.hi+1 then
    ⟨max a.n b.n,a.k,min a.lo b.lo,max a.hi b.hi⟩ else empty

theorem on_larger_prefix {w : ℕ → ℕ} {i j k q : ℕ} (smaller : i ≤ j)
    (h : Reach w (range i) k q) : Reach w (range j) k q := by
  obtain ⟨s,sub,card,sum⟩ := h
  exact ⟨s,sub.trans (Finset.range_mono smaller),card,sum⟩

theorem join_good {w : ℕ → ℕ} {a b : Band} (ha : Good w a) (hb : Good w b) : Good w (join a b) := by
  unfold join
  split
  · rename_i ok
    intro q hq ht
    change min a.lo b.lo ≤ q at hq
    change q ≤ max a.hi b.hi at ht
    change Reach w (range (max a.n b.n)) a.k q
    by_cases left : a.lo ≤ q ∧ q ≤ a.hi
    · exact on_larger_prefix (le_max_left _ _) (ha q left.1 left.2)
    · rw [ok.1]
      exact on_larger_prefix (le_max_right _ _) (hb q (by omega) (by omega))
  · exact empty_good w

end FourthQuotientCount.DAG

namespace FourthQuotientCount.DAG.Audit.Data
open Finset

def primes : Array ℕ := #[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823]
def atPrime (i : ℕ) := primes[i]?.getD 0
def weight (i : ℕ) := (atPrime i)^4/240
end FourthQuotientCount.DAG.Audit.Data

namespace FourthQuotientCount.DAG.Cells
open Finset
def CellOK (w : ℕ → ℕ) (n k v : ℕ) : Prop :=
  ∀ q, v.testBit q = true → Reach w (range n) k q

def mix (a b d cap : ℕ) : ℕ :=
  a ||| ((b <<< d) &&& ((1 <<< (cap+1))-1))

theorem cell_unit (w : ℕ → ℕ) (n : ℕ) : CellOK w n 0 1 := by
  intro q h
  exact empty_card.mpr (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)

theorem cell_empty (w : ℕ → ℕ) (n k : ℕ) : CellOK w n k 0 := by
  intro q h
  simp at h

theorem cell_step (w : ℕ → ℕ) (n k a b cap : ℕ)
    (skip : CellOK w n (k+1) a) (take : CellOK w n k b) :
    CellOK w (n+1) (k+1) (mix a b (w n) cap) := by
  intro q h
  rw [Finset.range_add_one,reach_step (by simp)]
  simp only [mix,Nat.testBit_lor,Nat.testBit_land,Bool.or_eq_true,Bool.and_eq_true,
    Nat.testBit_shiftLeft,decide_eq_true_eq] at h
  rcases h with h | ⟨⟨le,hit⟩,_⟩
  · exact Or.inl (skip q h)
  · exact Or.inr ⟨le,take (q-w n) hit⟩

def mixPlain (a b d : ℕ) : ℕ := a ||| (b <<< d)

theorem cell_step_plain (w : ℕ → ℕ) (n k a b : ℕ)
    (skip : CellOK w n (k+1) a) (take : CellOK w n k b) :
    CellOK w (n+1) (k+1) (mixPlain a b (w n)) := by
  intro q h
  rw [Finset.range_add_one,reach_step (by simp)]
  simp only [mixPlain,Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨le,hit⟩
  · exact Or.inl (skip q h)
  · exact Or.inr ⟨le,take (q-w n) hit⟩

def clip (v cap : ℕ) := v &&& ((1 <<< (cap+1))-1)

theorem cell_cut {w : ℕ → ℕ} {n k v : ℕ} (h : CellOK w n k v) (cap : ℕ) :
    CellOK w n k (clip v cap) := by
  intro q hq
  simp only [clip,Nat.testBit_land,Bool.and_eq_true] at hq
  exact h q hq.1

theorem cell_band {w : ℕ → ℕ} {n k v lo hi : ℕ} (sound : CellOK w n k v)
    (ok : fullMask v lo hi = true) : Good w ⟨n,k,lo,hi⟩ := by
  intro q a b
  exact sound q (fullMask_sound ok q a b)

end FourthQuotientCount.DAG.Cells

namespace FourthBroadStrict

def forceNat {β : Type} (x : ℕ) (ret : ℕ → β) : β :=
  match x with
  | 0 => ret 0
  | n+1 => ret (n+1)

def cut (x endAt : ℕ) : ℕ :=
  if x >>> endAt = 0 then x else x &&& ((1 <<< endAt)-1)

def merged {β : Type} (w endAt a b : ℕ) (ret : ℕ → β) : β :=
  if endAt=0 then ret 0 else
  forceNat (cut a endAt) (fun x =>
    if endAt≤w then ret x else
    forceNat (cut b (endAt-w)) (fun y =>
      forceNat (x ||| (y <<< w)) ret))

def build {β : Type} (w : ℕ) : List ℕ → ℕ → List ℕ → List ℕ → (List ℕ → β) → β
  | [], _, _, acc, ret => ret acc.reverse
  | c::cs, lower, old, acc, ret =>
    let upper := old.headD 0
    merged w c upper lower (fun x => build w cs upper old.tail (x::acc) ret)

def run {β : Type} : List (ℕ × List ℕ) → List ℕ → (List ℕ → β) → β
  | [], old, ret => ret old
  | (w,cs)::rest, old, ret =>
    build w cs 1 old.tail [1] (fun new => run rest new ret)

def check (steps : List (ℕ × List ℕ)) (k lo hi : ℕ) := run steps [1] fun rows =>
  let needed := (1 <<< (hi+1-lo))-1
  decide (((rows[k]?.getD 0 >>> lo) &&& needed) = needed)
end FourthBroadStrict

namespace FourthBroadStrict
open Finset FourthQuotientCount FourthQuotientCount.DAG FourthQuotientCount.DAG.Cells

def field (r : List ℕ) (k : ℕ) : ℕ := r[k]?.getD 0

@[simp] theorem force_eq {β : Type} (x : ℕ) (ret : ℕ → β) : forceNat x ret = ret x := by
  cases x <;> rfl

def value (w c a b : ℕ) :=
  if c=0 then 0 else if c≤w then cut a c else cut a c ||| (cut b (c-w) <<< w)

theorem merged_eq {β : Type} (w c a b : ℕ) (ret : ℕ → β) :
    merged w c a b ret = ret (value w c a b) := by
  by_cases h : c=0 <;> by_cases z : c≤w <;> simp [merged,value,h,z]

def cells (w : ℕ) : List ℕ → ℕ → List ℕ → List ℕ
  | [], _, _ => []
  | c::cs, lower, old => value w c (old.headD 0) lower :: cells w cs (old.headD 0) old.tail

theorem build_eq {β : Type} (w : ℕ) (cs : List ℕ) (lower : ℕ) (old acc : List ℕ)
    (ret : List ℕ → β) : build w cs lower old acc ret = ret (acc.reverse ++ cells w cs lower old) := by
  induction cs generalizing lower old acc with
  | nil => simp [build,cells]
  | cons c cs ih => simp [build,cells,merged_eq,ih,List.append_assoc]

def plain : List (ℕ × List ℕ) → List ℕ → List ℕ
  | [], old => old
  | (w,cs)::steps, old => plain steps (1 :: cells w cs 1 old.tail)

theorem run_eq {β : Type} (steps : List (ℕ × List ℕ)) (old : List ℕ) (ret : List ℕ → β) :
    run steps old ret = ret (plain steps old) := by
  induction steps generalizing old with
  | nil => rfl
  | cons a steps ih => obtain ⟨w,cs⟩ := a; simp [run,plain,build_eq,ih]

def aligned (w : ℕ → ℕ) : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | n, (a,_)::xs => decide (a=w n) && aligned w (n+1) xs

theorem cut_ok {w : ℕ → ℕ} {n k x : ℕ} (hx : CellOK w n k x) (c : ℕ) :
    CellOK w n k (cut x c) := by
  unfold cut
  split
  · exact hx
  · intro q h
    simp only [Nat.testBit_land,Bool.and_eq_true] at h
    exact hx q h.1

theorem value_ok {w : ℕ → ℕ} {n k a b : ℕ} (left : CellOK w n (k+1) a)
    (below : CellOK w n k b) (c : ℕ) : CellOK w (n+1) (k+1) (value (w n) c a b) := by
  unfold value
  split
  · exact cell_empty _ _ _
  · split
    · intro q h
      exact on_larger_prefix (Nat.le_succ _) (cut_ok left c q h)
    · exact cell_step_plain w n k _ _ (cut_ok left _) (cut_ok below _)

theorem head_eq (xs : List ℕ) : xs.headD 0 = field xs 0 := by cases xs <;> rfl

theorem field_tail (xs : List ℕ) (i : ℕ) : field xs.tail i = field xs (i+1) := by
  cases xs <;> rfl

theorem cells_ok {w : ℕ → ℕ} {n : ℕ} (cs : List ℕ) (j : ℕ) (lower : ℕ) (old : List ℕ)
    (low : CellOK w n j lower) (tail : ∀ i, CellOK w n (j+i+1) (field old i)) :
    ∀ i, CellOK w (n+1) (j+i+1) (field (cells (w n) cs lower old) i) := by
  induction cs generalizing j lower old with
  | nil =>
    intro i
    exact cell_empty _ _ _
  | cons c cs ih =>
    intro i
    cases i with
    | zero =>
      have h : CellOK w n (j+1) (old.headD 0) := by rw [head_eq]; simpa only [Nat.add_zero] using tail 0
      exact value_ok h low c
    | succ i =>
      have h : CellOK w n (j+1) (old.headD 0) := by rw [head_eq]; simpa only [Nat.add_zero] using tail 0
      have more (s : ℕ) : CellOK w n (j+1+s+1) (field old.tail s) := by
        rw [field_tail]
        simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using tail (s+1)
      have res := ih (j+1) (old.headD 0) old.tail h more i
      simpa [cells,field,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using res

def valid (w : ℕ → ℕ) (n : ℕ) (row : List ℕ) := ∀ k, CellOK w n k (field row k)

theorem next_ok {w : ℕ → ℕ} {n : ℕ} {old : List ℕ} (h : valid w n old) (cs : List ℕ) :
    valid w (n+1) (1::cells (w n) cs 1 old.tail) := by
  intro k
  cases k with
  | zero => exact cell_unit _ _
  | succ k =>
    have tail (i : ℕ) : CellOK w n (0+i+1) (field old.tail i) := by
      simpa [field_tail] using h (i+1)
    simpa only [Nat.zero_add,field,List.getElem?_cons_succ] using cells_ok cs 0 1 old.tail (cell_unit w n) tail k

theorem plain_ok (w : ℕ → ℕ) (ss : List (ℕ × List ℕ)) (n : ℕ) (old : List ℕ)
    (h : valid w n old) (hw : aligned w n ss=true) : valid w (n+ss.length) (plain ss old) := by
  induction ss generalizing n old with
  | nil => simpa [plain] using h
  | cons it ss ih =>
    obtain ⟨x,cs⟩ := it
    simp only [aligned,Bool.and_eq_true,decide_eq_true_eq] at hw
    rcases hw with ⟨rfl,hs⟩
    simpa [plain,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (n+1) _ (next_ok h cs) hs

end FourthBroadStrict

namespace FourthSuffixBank
open FourthBroadStrict

abbrev Probe := Nat × Nat × Nat
abbrev Step := Nat × List Nat × List Probe

end FourthSuffixBank

namespace FourthSuffixBank

def capsSchedule : List Step := [
  (10,[11],[]),
  (61,[62,72],[]),
  (119,[120,181,191],[]),
  (348,[349,468,529,539],[]),
  (543,[544,892,1011,1072,1082],[]),
  (1166,[1167,1710,2058,2177,2238,2248],[]),
  (2947,[2948,4114,4657,5005,5124,5185,5195],[]),
  (3848,[3849,6796,7962,8505,8853,8972,9033,9043],[]),
  (7809,[7810,11658,14605,15771,16314,16662,16781,16842,16852],[]),
  (11774,[11775,19584,23432,26379,27545,28088,28436,28555,28616,28626],[]),
  (14245,[14246,26020,33829,37677,40624,41790,42333,42681,42800,42861,42871],[]),
  (20332,[20333,34578,46352,54161,58009,60956,62122,62665,63013,63132,63193,63203],[]),
  (32877,[32878,53210,67455,79229,87038,90886,93833,94999,95542,95890,96009,96070,96080],[]),
  (50489,[50490,83367,103699,117944,129718,137527,141375,144322,145488,146031,146379,146498,146559,146569],[]),
  (57691,[57692,108181,141058,161390,175635,187409,195218,199066,202013,203179,203722,204070,204189,204250,204260],[]),
  (83963,[83964,141655,192144,225021,245353,259598,271372,279181,283029,285976,287142,287685,288033,288152,288213],[]),
  (105882,[105883,189846,247537,298026,330903,351235,365480,377254,385063,388911,391858,393024,393567,393915,394034],[]),
  (118326,[118327,224209,308172,365863,416352,449229,469561,483806,495580,503389,507237,510184,511350,511893,512241],[]),
  (162292,[162293,280619,386501,470464,528155,578644,611521,631853,646098,657872,665681,669529,672476,673642,674185],[]),
  (197743,[197744,360036,478362,584244,668207,725898,776387,809264,829596,843841,855615,863424,867272,870219,871385],[]),
  (261426,[261427,459170,621462,739788,845670,929633,987324,1037813,1070690,1091022,1105267,1117041,1124850,1128698,1131645],[]),
  (368872,[368873,630299,828042,990334,1108660,1214542,1298505,1356196,1406685,1439562,1459894,1474139,1485913,1493722,1497570],[]),
  (433585,[433586,802458,1063884,1261627,1423919,1542245,1648127,1732090,1789781,1840270,1873147,1893479,1907724,1919498,1927307],[]),
  (468962,[468963,902548,1271420,1532846,1730589,1892881,2011207,2117089,2201052,2258743,2309232,2342109,2362441,2376686,2388460],[]),
  (546165,[546166,1015128,1448713,1817585,2079011,2276754,2439046,2557372,2663254,2747217,2804908,2855397,2888274,2908606,2922851],[]),
  (588159,[588160,1134325,1603287,2036872,2405744,2667170,2864913,3027205,3145531,3251413,3335376,3393067,3443556,3476433,3496765],[]),
  (679364,[679365,1267524,1813689,2282651,2716236,3085108,3346534,3544277,3706569,3824895,3930777,4014740,4072431,4122920,4155797],[]),
  (1083936,[1083937,1763301,2351460,2897625,3366587,3800172,4169044,4430470,4628213,4790505,4908831,4648884,5098676,5156367,5206856],[]),
  (1227083,[1227084,2311020,2990384,3578543,4124708,4593670,5027255,5396127,5657553,5855296,6017588,4648884,5189446,5739715,5977394],[]),
  (1467814,[1467815,2694898,3778834,4458198,5046357,5592522,6061484,6495069,6863941,7125367,7323110,4648884,5189446,5739715,5977394],[(11,1796974,3854249),(12,1664574,4648883),(13,1625470,5189445)]),
  (1555421,[1555422,3023236,4250319,5334255,6013619,6601778,7147943,7616905,8050490,8419362,8680788],[]),
  (2053685,[2053686,3609107,5076921,6304004,7387940,8067304,8655463,9201628,9670590,10104175,10473047],[]),
  (2166190,[2166191,4219876,5775297,7243111,8470194,9554130,10233494,10821653,11367818,11836780,12270365],[]),
  (2531555,[2531556,4697746,6751431,8306852,9774666,11001749,12085685,12765049,13353208,13899373,14368335],[]),
  (2941299,[2941300,5472855,7639045,9692730,11248151,12715965,13943048,15026984,15706348,16294507,16840672],[]),
  (3240818,[3240819,6182118,8713673,10879863,12933548,14488969,15956783,17183866,18267802,18947166,19535325],[]),
  (3732271,[3732272,6973090,9914389,12445944,14612134,16665819,18221240,19689054,20916137,22000073,22679437],[]),
  (4277607,[4277608,8009879,11250697,14191996,16723551,18889741,20943426,22498847,23966661,25193744,26277680],[]),
  (4472013,[4472014,8749621,12481892,15722710,18664009,21195564,23361754,25415439,26970860,28438674,29665757],[]),
  (5545264,[5545265,10017278,14294885,18027156,21267974,24209273,26740828,28907018,30960703,32516124,33983938],[]),
  (5781200,[5781201,11326465,15798478,20076085,23808356,27049174,29990473,32522028,34688218,36741903,38297324],[]),
  (6275577,[6275578,12056778,17602042,22074055,26351662,30083933,33324751,36266050,38797605,40963795,43017480],[]),
  (6534330,[6534331,12809908,18591108,24136372,28608385,32885992,36618263,39859081,42800380,45331935,47498125],[]),
  (8258831,[8258832,14793162,21068739,26849939,32395203,36867216,41144823,44877094,48117912,51059211,53590766],[]),
  (10304056,[10304057,18562888,25097218,31372795,37153995,42699259,47171272,51448879,55181150,58421968,61363267],[]),
  (11063491,[11063492,21367548,29626379,36160709,42436286,48217486,53762750,58234763,62512370,66244641,69485459],[]),
  (11458577,[11458578,22522069,32826125,41084956,47619286,53894863,59676063,65221327,69693340,73970947,77703218],[]),
  (12280398,[12280399,23738976,34802467,45106523,53365354,59899684,66175261,71956461,77501725,81973738,86251345],[(11,1796974,56131326)]),
  (13595036,[13595037,25875435,37334012,48397503,58701559,66960390,73494720,79770297,85551497,91096761,95568774],[]),
  (14055844,[14055845,27650881,39931279,51389856,62453347,72757403,81016234,87550564,93826141,99607341,105152605],[]),
  (16538025,[16538026,30593870,44188906,56469304,67927881,78991372,89295428,97554259,104088589,110364166,116145366],[]),
  (18176960,[18176961,34714986,48770830,62365866,74646264,86104841,97168332,107472388,115731219,122265549,128541126],[]),
  (19934794,[19934795,38111755,54649780,68705624,82300660,94581058,106039635,117103126,127407182,135666013,142200343],[]),
  (21817143,[21817144,41751938,59928898,76466923,90522767,104117803,116398201,127856778,138920269,149224325,157483156],[]),
  (22473252,[19818668,44290396,64225190,82402150,98940175,112996019,126591055,138871453,150330030,161393521,171697577],[]),
  (24530581,[4357895,44349249,68820977,88755771,106932731,123470756,137526600,151121636,163402034,174860611,185924102],[]),
  (25978498,[0,30336393,70327747,94799475,114734269,132911229,149449254,163505098,177100134,189380532,200839109],[]),
  (26726033,[0,14987263,57062426,97053780,121525508,141460302,159637262,176175287,190231131,203826167,216106565],[]),
  (30708545,[0,0,45695808,87770971,127762325,152234053,172168847,190345807,206883832,220000001,220000001],[]),
  (37011975,[0,0,32692730,82707783,124782946,164774300,189246028,209180822,220000001,220000001,220000001],[]),
  (38978966,[0,0,17930372,71671696,121686749,163761912,203753266,220000001,220000001,220000001,220000001],[]),
  (39991354,[0,0,0,57921726,111663050,161678103,203753266,220000001,220000001,220000001,220000001],[]),
  (42075163,[0,0,0,39587192,99996889,153738213,203753266,220000001,220000001,220000001,220000001],[(10,2094317,185392425)]),
  (50015053,[0,0,0,27787730,89602245,150011942,203753266,220000001,220000001,220000001],[(9,4125174,166658874)]),
  (53741324,[0,0,0,16831542,81529054,143343569,203753266,220000001,220000001,220000001],[]),
  (60409697,[0,0,0,8031605,77241239,141938751,203753266,220000001,220000001],[]),
  (61814515,[0,0,0,0,69846120,139055754,203753266,220000001,220000001],[]),
  (64697512,[0,0,0,0,58955604,134543632,203753266,220000001,220000001],[(8,15976560,161551146)])]
end FourthSuffixBank

namespace FourthSuffixBank
open FourthBroadStrict FourthQuotientCount FourthQuotientCount.DAG FourthQuotientCount.DAG.Cells

def atStage (n : Nat) (p : Probe) : Band := ⟨n, p.1, p.2.1, p.2.2⟩

def agrees (w : Nat → Nat) : Nat → List Step → Bool
  | _, [] => true
  | n, (v, _, _)::more => decide (w n = v) && agrees w (n+1) more

theorem initial (w : Nat → Nat) : valid w 0 [1] := by
  intro i
  cases i with
  | zero => exact cell_unit _ _
  | succ i => exact cell_empty _ _ _

end FourthSuffixBank

namespace FourthSuffixBank
open FourthBroadStrict FourthQuotientCount.DAG

def arithmetic (xs : List Step) := xs.map (fun s => (s.1, s.2.1))

theorem aligned_arithmetic (w : Nat → Nat) (n : Nat) (ss : List Step)
    (h : agrees w n ss = true) : aligned w n (arithmetic ss) = true := by
  induction ss generalizing n with
  | nil => rfl
  | cons s more ih =>
    obtain ⟨v, cs, tests⟩ := s
    simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    simpa [arithmetic, aligned] using ih (n+1) h

def evaluate (xs : List Step) (old : List Nat) := run (arithmetic xs) old id

theorem evaluate_good (w : Nat → Nat) (n : Nat) (xs : List Step) (old : List Nat)
    (v : valid w n old) (ok : agrees w n xs = true) : valid w (n+xs.length) (evaluate xs old) := by
  simpa [evaluate, run_eq, arithmetic] using
    plain_ok w (arithmetic xs) n old v (aligned_arithmetic w n xs ok)

def valueAt : List Step → Nat → List Nat → Nat
  | [], k, old => field old k
  | s::rest, k, old =>
    if k = 0 then 1 else
      let c := s.2.1[k-1]?.getD 0
      value s.1 c (valueAt rest k old) (valueAt rest (k-1) old)

private theorem field_after (w : Nat) (cs : List Nat) (k : Nat) (old : List Nat)
    (one : field old 0 = 1) :
    field (1::cells w cs 1 old.tail) k =
      if k=0 then 1 else value w (cs[k-1]?.getD 0) (field old k) (field old (k-1)) := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
    have compute (limits : List Nat) (prior : Nat) (data : List Nat) (j : Nat) :
        field (cells w limits prior data) j = value w (limits[j]?.getD 0) (field data j)
          (if j=0 then prior else field data (j-1)) := by
      induction limits generalizing prior data j with
      | nil => simp [cells,field,value]
      | cons c cs ih =>
        cases j with
        | zero => cases data <;> rfl
        | succ j =>
          simp only [cells,field,List.getElem?_cons_succ, Nat.succ_ne_zero, ↓reduceIte,
            Nat.add_one_sub_one] at *
          rw [ih]
          cases j <;> cases data <;> rfl
    change field (cells w cs 1 old.tail) k = _
    rw [compute,field_tail]
    cases k with
    | zero => simp [one]
    | succ k => simp [field_tail]

private theorem eval_append (xs : List Step) (s : Step) (old : List Nat) :
    evaluate (xs ++ [s]) old = 1::cells s.1 s.2.1 1 (evaluate xs old).tail := by
  simp only [evaluate, run_eq, arithmetic, List.map_append, List.map_cons, List.map_nil,
    id_eq]
  induction xs generalizing old with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem eval_first (xs : List Step) (old : List Nat) (h : field old 0 = 1) :
    field (evaluate xs old) 0 = 1 := by
  induction xs using List.reverseRecOn with
  | nil => exact h
  | append_singleton xs s ih => rw [eval_append]; rfl

theorem valueAt_eq (xs : List Step) (k : Nat) (old : List Nat) (one : field old 0 = 1) :
    valueAt xs.reverse k old = field (evaluate xs old) k := by
  induction xs using List.reverseRecOn generalizing k with
  | nil => rfl
  | append_singleton xs s ih =>
    rw [List.reverse_append,eval_append,field_after _ _ _ _ (eval_first _ _ one)]
    simp [valueAt,ih]

end FourthSuffixBank

namespace FourthSuffixBank
open FourthBroadStrict FourthQuotientCount.DAG FourthQuotientCount.DAG.Cells

theorem checkpoint_valid {w : Nat → Nat} (n : Nat) (xs : List Step) (old next : List Nat)
    (ok : agrees w n xs = true) (ho : valid w n old) (one : field old 0 = 1)
    (each : ∀ k, k < next.length → field next k = valueAt xs.reverse k old) :
    valid w (n+xs.length) next := by
  intro k
  by_cases h : k < next.length
  · rw [each k h, valueAt_eq _ _ _ one]
    exact evaluate_good w n xs old ho ok k
  · have e : next[k]? = none := List.getElem?_eq_none (by omega)
    simp only [field,e,Option.getD_none]
    exact cell_empty _ _ _

def allOnes (v lo hi : Nat) : Bool :=
  let ones := (1 <<< (hi+1-lo)) - 1
  decide (((v >>> lo) &&& ones) = ones)

theorem read_band {w : Nat → Nat} (n : Nat) (xs : List Step) (old : List Nat)
    (ok : agrees w n xs = true) (ho : valid w n old) (one : field old 0 = 1)
    (k lo hi : Nat) (hit : allOnes (valueAt xs.reverse k old) lo hi = true) :
    Good w ⟨n+xs.length,k,lo,hi⟩ := by
  have right := evaluate_good w n xs old ho ok k
  apply cell_band right
  rw [←valueAt_eq _ _ _ one]
  simpa only [allOnes,FourthQuotientCount.fullMask,Nat.one_shiftLeft,
    Nat.and_two_pow_sub_one_eq_mod] using hit

end FourthSuffixBank

namespace FourthSuffixBank
open FourthBroadStrict

/-- This computes proposed checkpoint literals. Their correctness is checked per output cell. -/
def proposed (steps : List Step) (first count : Nat) : List Nat := Id.run do
  let size := first+count
  let mut row : Array Nat := (Array.replicate size 0).set! 0 1
  for item in steps do
    let cs := item.2.1.toArray
    for j in [:size-1] do
      let k := size-1-j
      let c := cs[k-1]?.getD 0
      row := row.set! k (value item.1 c (row[k]?.getD 0) (row[k-1]?.getD 0))
  return (row.extract first size).toList

end FourthSuffixBank

namespace FourthSuffixBank
open FourthBroadStrict FourthQuotientCount.DAG FourthQuotientCount.DAG.Audit.Data

def segment (a b : Nat) := (capsSchedule.drop a).take (b-a)
def selected (n : Nat) : List Probe := (capsSchedule[n-1]?.getD (0,[],[])).2.2
def StageGood (n : Nat) := ∀ p ∈ selected n, Good weight (atStage n p)

def stageCheck (a n : Nat) (old : List Nat) :=
  (selected n).all (fun p => allOnes (valueAt (segment a n).reverse p.1 old) p.2.1 p.2.2)

theorem stage_from {a n : Nat} {old : List Nat} (h : valid weight a old)
    (one : field old 0 = 1) (shape : a+(segment a n).length = n)
    (agree : agrees weight a (segment a n) = true) (bank : stageCheck a n old = true) : StageGood n := by
  intro p hp
  have hit := List.all_eq_true.mp bank p hp
  simpa only [shape,atStage] using read_band a (segment a n) old agree h one p.1 p.2.1 p.2.2 hit

end FourthSuffixBank

namespace FourthSuffixBank.Cert
open FourthBroadStrict FourthQuotientCount.DAG FourthQuotientCount.DAG.Audit.Data

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def r0 : List Nat := [1]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok0 : valid weight 0 r0 := initial weight
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one0 : field r0 0 = 1 := rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n10_0 : List Nat := eval% proposed (capsSchedule.take 10) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n10_3 : List Nat := eval% proposed (capsSchedule.take 10) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n10_6 : List Nat := eval% proposed (capsSchedule.take 10) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n10_9 : List Nat := eval% proposed (capsSchedule.take 10) 9 2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r10 : List Nat := n10_0 ++ n10_3 ++ n10_6 ++ n10_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len10 : r10.length = 11 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one10 : field r10 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_0 : field r10 0 = valueAt ((capsSchedule.drop 0).take 10).reverse 0 r0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_1 : field r10 1 = valueAt ((capsSchedule.drop 0).take 10).reverse 1 r0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_2 : field r10 2 = valueAt ((capsSchedule.drop 0).take 10).reverse 2 r0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_3 : field r10 3 = valueAt ((capsSchedule.drop 0).take 10).reverse 3 r0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_4 : field r10 4 = valueAt ((capsSchedule.drop 0).take 10).reverse 4 r0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_5 : field r10 5 = valueAt ((capsSchedule.drop 0).take 10).reverse 5 r0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_6 : field r10 6 = valueAt ((capsSchedule.drop 0).take 10).reverse 6 r0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_7 : field r10 7 = valueAt ((capsSchedule.drop 0).take 10).reverse 7 r0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_8 : field r10 8 = valueAt ((capsSchedule.drop 0).take 10).reverse 8 r0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_9 : field r10 9 = valueAt ((capsSchedule.drop 0).take 10).reverse 9 r0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge10_10 : field r10 10 = valueAt ((capsSchedule.drop 0).take 10).reverse 10 r0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok10 : valid weight 10 r10 := by
  have shape : 0 + ((capsSchedule.drop 0).take 10).length = 10 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 0 ((capsSchedule.drop 0).take 10) r0 r10 (by decide +kernel) ok0 one0
  intro k hk; rw [len10] at hk
  interval_cases k
  · exact edge10_0
  · exact edge10_1
  · exact edge10_2
  · exact edge10_3
  · exact edge10_4
  · exact edge10_5
  · exact edge10_6
  · exact edge10_7
  · exact edge10_8
  · exact edge10_9
  · exact edge10_10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n20_0 : List Nat := eval% proposed (capsSchedule.take 20) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n20_3 : List Nat := eval% proposed (capsSchedule.take 20) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n20_6 : List Nat := eval% proposed (capsSchedule.take 20) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n20_9 : List Nat := eval% proposed (capsSchedule.take 20) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n20_12 : List Nat := eval% proposed (capsSchedule.take 20) 12 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n20_15 : List Nat := eval% proposed (capsSchedule.take 20) 15 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r20 : List Nat := n20_0 ++ n20_3 ++ n20_6 ++ n20_9 ++ n20_12 ++ n20_15
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len20 : r20.length = 16 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one20 : field r20 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_0 : field r20 0 = valueAt ((capsSchedule.drop 10).take 10).reverse 0 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_1 : field r20 1 = valueAt ((capsSchedule.drop 10).take 10).reverse 1 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_2 : field r20 2 = valueAt ((capsSchedule.drop 10).take 10).reverse 2 r10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_3 : field r20 3 = valueAt ((capsSchedule.drop 10).take 10).reverse 3 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_4 : field r20 4 = valueAt ((capsSchedule.drop 10).take 10).reverse 4 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_5 : field r20 5 = valueAt ((capsSchedule.drop 10).take 10).reverse 5 r10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_6 : field r20 6 = valueAt ((capsSchedule.drop 10).take 10).reverse 6 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_7 : field r20 7 = valueAt ((capsSchedule.drop 10).take 10).reverse 7 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_8 : field r20 8 = valueAt ((capsSchedule.drop 10).take 10).reverse 8 r10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_9 : field r20 9 = valueAt ((capsSchedule.drop 10).take 10).reverse 9 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_10 : field r20 10 = valueAt ((capsSchedule.drop 10).take 10).reverse 10 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_11 : field r20 11 = valueAt ((capsSchedule.drop 10).take 10).reverse 11 r10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_12 : field r20 12 = valueAt ((capsSchedule.drop 10).take 10).reverse 12 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_13 : field r20 13 = valueAt ((capsSchedule.drop 10).take 10).reverse 13 r10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_14 : field r20 14 = valueAt ((capsSchedule.drop 10).take 10).reverse 14 r10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge20_15 : field r20 15 = valueAt ((capsSchedule.drop 10).take 10).reverse 15 r10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok20 : valid weight 20 r20 := by
  have shape : 10 + ((capsSchedule.drop 10).take 10).length = 20 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 10 ((capsSchedule.drop 10).take 10) r10 r20 (by decide +kernel) ok10 one10
  intro k hk; rw [len20] at hk
  interval_cases k
  · exact edge20_0
  · exact edge20_1
  · exact edge20_2
  · exact edge20_3
  · exact edge20_4
  · exact edge20_5
  · exact edge20_6
  · exact edge20_7
  · exact edge20_8
  · exact edge20_9
  · exact edge20_10
  · exact edge20_11
  · exact edge20_12
  · exact edge20_13
  · exact edge20_14
  · exact edge20_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n25_0 : List Nat := eval% proposed (capsSchedule.take 25) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n25_3 : List Nat := eval% proposed (capsSchedule.take 25) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n25_6 : List Nat := eval% proposed (capsSchedule.take 25) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n25_9 : List Nat := eval% proposed (capsSchedule.take 25) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n25_12 : List Nat := eval% proposed (capsSchedule.take 25) 12 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n25_15 : List Nat := eval% proposed (capsSchedule.take 25) 15 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r25 : List Nat := n25_0 ++ n25_3 ++ n25_6 ++ n25_9 ++ n25_12 ++ n25_15
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len25 : r25.length = 16 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one25 : field r25 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_0 : field r25 0 = valueAt ((capsSchedule.drop 20).take 5).reverse 0 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_1 : field r25 1 = valueAt ((capsSchedule.drop 20).take 5).reverse 1 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_2 : field r25 2 = valueAt ((capsSchedule.drop 20).take 5).reverse 2 r20 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_3 : field r25 3 = valueAt ((capsSchedule.drop 20).take 5).reverse 3 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_4 : field r25 4 = valueAt ((capsSchedule.drop 20).take 5).reverse 4 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_5 : field r25 5 = valueAt ((capsSchedule.drop 20).take 5).reverse 5 r20 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_6 : field r25 6 = valueAt ((capsSchedule.drop 20).take 5).reverse 6 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_7 : field r25 7 = valueAt ((capsSchedule.drop 20).take 5).reverse 7 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_8 : field r25 8 = valueAt ((capsSchedule.drop 20).take 5).reverse 8 r20 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_9 : field r25 9 = valueAt ((capsSchedule.drop 20).take 5).reverse 9 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_10 : field r25 10 = valueAt ((capsSchedule.drop 20).take 5).reverse 10 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_11 : field r25 11 = valueAt ((capsSchedule.drop 20).take 5).reverse 11 r20 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_12 : field r25 12 = valueAt ((capsSchedule.drop 20).take 5).reverse 12 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_13 : field r25 13 = valueAt ((capsSchedule.drop 20).take 5).reverse 13 r20 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_14 : field r25 14 = valueAt ((capsSchedule.drop 20).take 5).reverse 14 r20 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge25_15 : field r25 15 = valueAt ((capsSchedule.drop 20).take 5).reverse 15 r20 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok25 : valid weight 25 r25 := by
  have shape : 20 + ((capsSchedule.drop 20).take 5).length = 25 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 20 ((capsSchedule.drop 20).take 5) r20 r25 (by decide +kernel) ok20 one20
  intro k hk; rw [len25] at hk
  interval_cases k
  · exact edge25_0
  · exact edge25_1
  · exact edge25_2
  · exact edge25_3
  · exact edge25_4
  · exact edge25_5
  · exact edge25_6
  · exact edge25_7
  · exact edge25_8
  · exact edge25_9
  · exact edge25_10
  · exact edge25_11
  · exact edge25_12
  · exact edge25_13
  · exact edge25_14
  · exact edge25_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n30_0 : List Nat := eval% proposed (capsSchedule.take 30) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n30_3 : List Nat := eval% proposed (capsSchedule.take 30) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n30_6 : List Nat := eval% proposed (capsSchedule.take 30) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n30_9 : List Nat := eval% proposed (capsSchedule.take 30) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n30_12 : List Nat := eval% proposed (capsSchedule.take 30) 12 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n30_15 : List Nat := eval% proposed (capsSchedule.take 30) 15 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r30 : List Nat := n30_0 ++ n30_3 ++ n30_6 ++ n30_9 ++ n30_12 ++ n30_15
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len30 : r30.length = 16 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one30 : field r30 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_0 : field r30 0 = valueAt ((capsSchedule.drop 25).take 5).reverse 0 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_1 : field r30 1 = valueAt ((capsSchedule.drop 25).take 5).reverse 1 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_2 : field r30 2 = valueAt ((capsSchedule.drop 25).take 5).reverse 2 r25 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_3 : field r30 3 = valueAt ((capsSchedule.drop 25).take 5).reverse 3 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_4 : field r30 4 = valueAt ((capsSchedule.drop 25).take 5).reverse 4 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_5 : field r30 5 = valueAt ((capsSchedule.drop 25).take 5).reverse 5 r25 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_6 : field r30 6 = valueAt ((capsSchedule.drop 25).take 5).reverse 6 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_7 : field r30 7 = valueAt ((capsSchedule.drop 25).take 5).reverse 7 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_8 : field r30 8 = valueAt ((capsSchedule.drop 25).take 5).reverse 8 r25 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_9 : field r30 9 = valueAt ((capsSchedule.drop 25).take 5).reverse 9 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_10 : field r30 10 = valueAt ((capsSchedule.drop 25).take 5).reverse 10 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_11 : field r30 11 = valueAt ((capsSchedule.drop 25).take 5).reverse 11 r25 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_12 : field r30 12 = valueAt ((capsSchedule.drop 25).take 5).reverse 12 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_13 : field r30 13 = valueAt ((capsSchedule.drop 25).take 5).reverse 13 r25 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_14 : field r30 14 = valueAt ((capsSchedule.drop 25).take 5).reverse 14 r25 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge30_15 : field r30 15 = valueAt ((capsSchedule.drop 25).take 5).reverse 15 r25 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok30 : valid weight 30 r30 := by
  have shape : 25 + ((capsSchedule.drop 25).take 5).length = 30 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 25 ((capsSchedule.drop 25).take 5) r25 r30 (by decide +kernel) ok25 one25
  intro k hk; rw [len30] at hk
  interval_cases k
  · exact edge30_0
  · exact edge30_1
  · exact edge30_2
  · exact edge30_3
  · exact edge30_4
  · exact edge30_5
  · exact edge30_6
  · exact edge30_7
  · exact edge30_8
  · exact edge30_9
  · exact edge30_10
  · exact edge30_11
  · exact edge30_12
  · exact edge30_13
  · exact edge30_14
  · exact edge30_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n35_0 : List Nat := eval% proposed (capsSchedule.take 35) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n35_3 : List Nat := eval% proposed (capsSchedule.take 35) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n35_6 : List Nat := eval% proposed (capsSchedule.take 35) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n35_9 : List Nat := eval% proposed (capsSchedule.take 35) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r35 : List Nat := n35_0 ++ n35_3 ++ n35_6 ++ n35_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len35 : r35.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one35 : field r35 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_0 : field r35 0 = valueAt ((capsSchedule.drop 30).take 5).reverse 0 r30 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_1 : field r35 1 = valueAt ((capsSchedule.drop 30).take 5).reverse 1 r30 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_2 : field r35 2 = valueAt ((capsSchedule.drop 30).take 5).reverse 2 r30 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_3 : field r35 3 = valueAt ((capsSchedule.drop 30).take 5).reverse 3 r30 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_4 : field r35 4 = valueAt ((capsSchedule.drop 30).take 5).reverse 4 r30 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_5 : field r35 5 = valueAt ((capsSchedule.drop 30).take 5).reverse 5 r30 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_6 : field r35 6 = valueAt ((capsSchedule.drop 30).take 5).reverse 6 r30 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_7 : field r35 7 = valueAt ((capsSchedule.drop 30).take 5).reverse 7 r30 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_8 : field r35 8 = valueAt ((capsSchedule.drop 30).take 5).reverse 8 r30 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_9 : field r35 9 = valueAt ((capsSchedule.drop 30).take 5).reverse 9 r30 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_10 : field r35 10 = valueAt ((capsSchedule.drop 30).take 5).reverse 10 r30 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge35_11 : field r35 11 = valueAt ((capsSchedule.drop 30).take 5).reverse 11 r30 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok35 : valid weight 35 r35 := by
  have shape : 30 + ((capsSchedule.drop 30).take 5).length = 35 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 30 ((capsSchedule.drop 30).take 5) r30 r35 (by decide +kernel) ok30 one30
  intro k hk; rw [len35] at hk
  interval_cases k
  · exact edge35_0
  · exact edge35_1
  · exact edge35_2
  · exact edge35_3
  · exact edge35_4
  · exact edge35_5
  · exact edge35_6
  · exact edge35_7
  · exact edge35_8
  · exact edge35_9
  · exact edge35_10
  · exact edge35_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n40_0 : List Nat := eval% proposed (capsSchedule.take 40) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n40_3 : List Nat := eval% proposed (capsSchedule.take 40) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n40_6 : List Nat := eval% proposed (capsSchedule.take 40) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n40_9 : List Nat := eval% proposed (capsSchedule.take 40) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r40 : List Nat := n40_0 ++ n40_3 ++ n40_6 ++ n40_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len40 : r40.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one40 : field r40 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_0 : field r40 0 = valueAt ((capsSchedule.drop 35).take 5).reverse 0 r35 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_1 : field r40 1 = valueAt ((capsSchedule.drop 35).take 5).reverse 1 r35 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_2 : field r40 2 = valueAt ((capsSchedule.drop 35).take 5).reverse 2 r35 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_3 : field r40 3 = valueAt ((capsSchedule.drop 35).take 5).reverse 3 r35 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_4 : field r40 4 = valueAt ((capsSchedule.drop 35).take 5).reverse 4 r35 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_5 : field r40 5 = valueAt ((capsSchedule.drop 35).take 5).reverse 5 r35 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_6 : field r40 6 = valueAt ((capsSchedule.drop 35).take 5).reverse 6 r35 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_7 : field r40 7 = valueAt ((capsSchedule.drop 35).take 5).reverse 7 r35 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_8 : field r40 8 = valueAt ((capsSchedule.drop 35).take 5).reverse 8 r35 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_9 : field r40 9 = valueAt ((capsSchedule.drop 35).take 5).reverse 9 r35 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_10 : field r40 10 = valueAt ((capsSchedule.drop 35).take 5).reverse 10 r35 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge40_11 : field r40 11 = valueAt ((capsSchedule.drop 35).take 5).reverse 11 r35 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok40 : valid weight 40 r40 := by
  have shape : 35 + ((capsSchedule.drop 35).take 5).length = 40 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 35 ((capsSchedule.drop 35).take 5) r35 r40 (by decide +kernel) ok35 one35
  intro k hk; rw [len40] at hk
  interval_cases k
  · exact edge40_0
  · exact edge40_1
  · exact edge40_2
  · exact edge40_3
  · exact edge40_4
  · exact edge40_5
  · exact edge40_6
  · exact edge40_7
  · exact edge40_8
  · exact edge40_9
  · exact edge40_10
  · exact edge40_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n43_0 : List Nat := eval% proposed (capsSchedule.take 43) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n43_3 : List Nat := eval% proposed (capsSchedule.take 43) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n43_6 : List Nat := eval% proposed (capsSchedule.take 43) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n43_9 : List Nat := eval% proposed (capsSchedule.take 43) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r43 : List Nat := n43_0 ++ n43_3 ++ n43_6 ++ n43_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len43 : r43.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one43 : field r43 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_0 : field r43 0 = valueAt ((capsSchedule.drop 40).take 3).reverse 0 r40 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_1 : field r43 1 = valueAt ((capsSchedule.drop 40).take 3).reverse 1 r40 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_2 : field r43 2 = valueAt ((capsSchedule.drop 40).take 3).reverse 2 r40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_3 : field r43 3 = valueAt ((capsSchedule.drop 40).take 3).reverse 3 r40 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_4 : field r43 4 = valueAt ((capsSchedule.drop 40).take 3).reverse 4 r40 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_5 : field r43 5 = valueAt ((capsSchedule.drop 40).take 3).reverse 5 r40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_6 : field r43 6 = valueAt ((capsSchedule.drop 40).take 3).reverse 6 r40 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_7 : field r43 7 = valueAt ((capsSchedule.drop 40).take 3).reverse 7 r40 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_8 : field r43 8 = valueAt ((capsSchedule.drop 40).take 3).reverse 8 r40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_9 : field r43 9 = valueAt ((capsSchedule.drop 40).take 3).reverse 9 r40 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_10 : field r43 10 = valueAt ((capsSchedule.drop 40).take 3).reverse 10 r40 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge43_11 : field r43 11 = valueAt ((capsSchedule.drop 40).take 3).reverse 11 r40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok43 : valid weight 43 r43 := by
  have shape : 40 + ((capsSchedule.drop 40).take 3).length = 43 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 40 ((capsSchedule.drop 40).take 3) r40 r43 (by decide +kernel) ok40 one40
  intro k hk; rw [len43] at hk
  interval_cases k
  · exact edge43_0
  · exact edge43_1
  · exact edge43_2
  · exact edge43_3
  · exact edge43_4
  · exact edge43_5
  · exact edge43_6
  · exact edge43_7
  · exact edge43_8
  · exact edge43_9
  · exact edge43_10
  · exact edge43_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n46_0 : List Nat := eval% proposed (capsSchedule.take 46) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n46_3 : List Nat := eval% proposed (capsSchedule.take 46) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n46_6 : List Nat := eval% proposed (capsSchedule.take 46) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n46_9 : List Nat := eval% proposed (capsSchedule.take 46) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r46 : List Nat := n46_0 ++ n46_3 ++ n46_6 ++ n46_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len46 : r46.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one46 : field r46 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_0 : field r46 0 = valueAt ((capsSchedule.drop 43).take 3).reverse 0 r43 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_1 : field r46 1 = valueAt ((capsSchedule.drop 43).take 3).reverse 1 r43 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_2 : field r46 2 = valueAt ((capsSchedule.drop 43).take 3).reverse 2 r43 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_3 : field r46 3 = valueAt ((capsSchedule.drop 43).take 3).reverse 3 r43 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_4 : field r46 4 = valueAt ((capsSchedule.drop 43).take 3).reverse 4 r43 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_5 : field r46 5 = valueAt ((capsSchedule.drop 43).take 3).reverse 5 r43 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_6 : field r46 6 = valueAt ((capsSchedule.drop 43).take 3).reverse 6 r43 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_7 : field r46 7 = valueAt ((capsSchedule.drop 43).take 3).reverse 7 r43 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_8 : field r46 8 = valueAt ((capsSchedule.drop 43).take 3).reverse 8 r43 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_9 : field r46 9 = valueAt ((capsSchedule.drop 43).take 3).reverse 9 r43 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_10 : field r46 10 = valueAt ((capsSchedule.drop 43).take 3).reverse 10 r43 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge46_11 : field r46 11 = valueAt ((capsSchedule.drop 43).take 3).reverse 11 r43 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok46 : valid weight 46 r46 := by
  have shape : 43 + ((capsSchedule.drop 43).take 3).length = 46 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 43 ((capsSchedule.drop 43).take 3) r43 r46 (by decide +kernel) ok43 one43
  intro k hk; rw [len46] at hk
  interval_cases k
  · exact edge46_0
  · exact edge46_1
  · exact edge46_2
  · exact edge46_3
  · exact edge46_4
  · exact edge46_5
  · exact edge46_6
  · exact edge46_7
  · exact edge46_8
  · exact edge46_9
  · exact edge46_10
  · exact edge46_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n49_0 : List Nat := eval% proposed (capsSchedule.take 49) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n49_3 : List Nat := eval% proposed (capsSchedule.take 49) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n49_6 : List Nat := eval% proposed (capsSchedule.take 49) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n49_9 : List Nat := eval% proposed (capsSchedule.take 49) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r49 : List Nat := n49_0 ++ n49_3 ++ n49_6 ++ n49_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len49 : r49.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one49 : field r49 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_0 : field r49 0 = valueAt ((capsSchedule.drop 46).take 3).reverse 0 r46 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_1 : field r49 1 = valueAt ((capsSchedule.drop 46).take 3).reverse 1 r46 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_2 : field r49 2 = valueAt ((capsSchedule.drop 46).take 3).reverse 2 r46 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_3 : field r49 3 = valueAt ((capsSchedule.drop 46).take 3).reverse 3 r46 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_4 : field r49 4 = valueAt ((capsSchedule.drop 46).take 3).reverse 4 r46 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_5 : field r49 5 = valueAt ((capsSchedule.drop 46).take 3).reverse 5 r46 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_6 : field r49 6 = valueAt ((capsSchedule.drop 46).take 3).reverse 6 r46 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_7 : field r49 7 = valueAt ((capsSchedule.drop 46).take 3).reverse 7 r46 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_8 : field r49 8 = valueAt ((capsSchedule.drop 46).take 3).reverse 8 r46 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_9 : field r49 9 = valueAt ((capsSchedule.drop 46).take 3).reverse 9 r46 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_10 : field r49 10 = valueAt ((capsSchedule.drop 46).take 3).reverse 10 r46 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge49_11 : field r49 11 = valueAt ((capsSchedule.drop 46).take 3).reverse 11 r46 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok49 : valid weight 49 r49 := by
  have shape : 46 + ((capsSchedule.drop 46).take 3).length = 49 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 46 ((capsSchedule.drop 46).take 3) r46 r49 (by decide +kernel) ok46 one46
  intro k hk; rw [len49] at hk
  interval_cases k
  · exact edge49_0
  · exact edge49_1
  · exact edge49_2
  · exact edge49_3
  · exact edge49_4
  · exact edge49_5
  · exact edge49_6
  · exact edge49_7
  · exact edge49_8
  · exact edge49_9
  · exact edge49_10
  · exact edge49_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n52_0 : List Nat := eval% proposed (capsSchedule.take 52) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n52_3 : List Nat := eval% proposed (capsSchedule.take 52) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n52_6 : List Nat := eval% proposed (capsSchedule.take 52) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n52_9 : List Nat := eval% proposed (capsSchedule.take 52) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r52 : List Nat := n52_0 ++ n52_3 ++ n52_6 ++ n52_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len52 : r52.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one52 : field r52 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_0 : field r52 0 = valueAt ((capsSchedule.drop 49).take 3).reverse 0 r49 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_1 : field r52 1 = valueAt ((capsSchedule.drop 49).take 3).reverse 1 r49 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_2 : field r52 2 = valueAt ((capsSchedule.drop 49).take 3).reverse 2 r49 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_3 : field r52 3 = valueAt ((capsSchedule.drop 49).take 3).reverse 3 r49 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_4 : field r52 4 = valueAt ((capsSchedule.drop 49).take 3).reverse 4 r49 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_5 : field r52 5 = valueAt ((capsSchedule.drop 49).take 3).reverse 5 r49 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_6 : field r52 6 = valueAt ((capsSchedule.drop 49).take 3).reverse 6 r49 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_7 : field r52 7 = valueAt ((capsSchedule.drop 49).take 3).reverse 7 r49 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_8 : field r52 8 = valueAt ((capsSchedule.drop 49).take 3).reverse 8 r49 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_9 : field r52 9 = valueAt ((capsSchedule.drop 49).take 3).reverse 9 r49 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_10 : field r52 10 = valueAt ((capsSchedule.drop 49).take 3).reverse 10 r49 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge52_11 : field r52 11 = valueAt ((capsSchedule.drop 49).take 3).reverse 11 r49 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok52 : valid weight 52 r52 := by
  have shape : 49 + ((capsSchedule.drop 49).take 3).length = 52 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 49 ((capsSchedule.drop 49).take 3) r49 r52 (by decide +kernel) ok49 one49
  intro k hk; rw [len52] at hk
  interval_cases k
  · exact edge52_0
  · exact edge52_1
  · exact edge52_2
  · exact edge52_3
  · exact edge52_4
  · exact edge52_5
  · exact edge52_6
  · exact edge52_7
  · exact edge52_8
  · exact edge52_9
  · exact edge52_10
  · exact edge52_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n55_0 : List Nat := eval% proposed (capsSchedule.take 55) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n55_3 : List Nat := eval% proposed (capsSchedule.take 55) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n55_6 : List Nat := eval% proposed (capsSchedule.take 55) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n55_9 : List Nat := eval% proposed (capsSchedule.take 55) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r55 : List Nat := n55_0 ++ n55_3 ++ n55_6 ++ n55_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len55 : r55.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one55 : field r55 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_0 : field r55 0 = valueAt ((capsSchedule.drop 52).take 3).reverse 0 r52 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_1 : field r55 1 = valueAt ((capsSchedule.drop 52).take 3).reverse 1 r52 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_2 : field r55 2 = valueAt ((capsSchedule.drop 52).take 3).reverse 2 r52 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_3 : field r55 3 = valueAt ((capsSchedule.drop 52).take 3).reverse 3 r52 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_4 : field r55 4 = valueAt ((capsSchedule.drop 52).take 3).reverse 4 r52 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_5 : field r55 5 = valueAt ((capsSchedule.drop 52).take 3).reverse 5 r52 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_6 : field r55 6 = valueAt ((capsSchedule.drop 52).take 3).reverse 6 r52 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_7 : field r55 7 = valueAt ((capsSchedule.drop 52).take 3).reverse 7 r52 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_8 : field r55 8 = valueAt ((capsSchedule.drop 52).take 3).reverse 8 r52 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_9 : field r55 9 = valueAt ((capsSchedule.drop 52).take 3).reverse 9 r52 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_10 : field r55 10 = valueAt ((capsSchedule.drop 52).take 3).reverse 10 r52 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge55_11 : field r55 11 = valueAt ((capsSchedule.drop 52).take 3).reverse 11 r52 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok55 : valid weight 55 r55 := by
  have shape : 52 + ((capsSchedule.drop 52).take 3).length = 55 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 52 ((capsSchedule.drop 52).take 3) r52 r55 (by decide +kernel) ok52 one52
  intro k hk; rw [len55] at hk
  interval_cases k
  · exact edge55_0
  · exact edge55_1
  · exact edge55_2
  · exact edge55_3
  · exact edge55_4
  · exact edge55_5
  · exact edge55_6
  · exact edge55_7
  · exact edge55_8
  · exact edge55_9
  · exact edge55_10
  · exact edge55_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n58_0 : List Nat := eval% proposed (capsSchedule.take 58) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n58_3 : List Nat := eval% proposed (capsSchedule.take 58) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n58_6 : List Nat := eval% proposed (capsSchedule.take 58) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n58_9 : List Nat := eval% proposed (capsSchedule.take 58) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r58 : List Nat := n58_0 ++ n58_3 ++ n58_6 ++ n58_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len58 : r58.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one58 : field r58 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_0 : field r58 0 = valueAt ((capsSchedule.drop 55).take 3).reverse 0 r55 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_1 : field r58 1 = valueAt ((capsSchedule.drop 55).take 3).reverse 1 r55 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_2 : field r58 2 = valueAt ((capsSchedule.drop 55).take 3).reverse 2 r55 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_3 : field r58 3 = valueAt ((capsSchedule.drop 55).take 3).reverse 3 r55 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_4 : field r58 4 = valueAt ((capsSchedule.drop 55).take 3).reverse 4 r55 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_5 : field r58 5 = valueAt ((capsSchedule.drop 55).take 3).reverse 5 r55 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_6 : field r58 6 = valueAt ((capsSchedule.drop 55).take 3).reverse 6 r55 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_7 : field r58 7 = valueAt ((capsSchedule.drop 55).take 3).reverse 7 r55 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_8 : field r58 8 = valueAt ((capsSchedule.drop 55).take 3).reverse 8 r55 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_9 : field r58 9 = valueAt ((capsSchedule.drop 55).take 3).reverse 9 r55 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_10 : field r58 10 = valueAt ((capsSchedule.drop 55).take 3).reverse 10 r55 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge58_11 : field r58 11 = valueAt ((capsSchedule.drop 55).take 3).reverse 11 r55 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok58 : valid weight 58 r58 := by
  have shape : 55 + ((capsSchedule.drop 55).take 3).length = 58 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 55 ((capsSchedule.drop 55).take 3) r55 r58 (by decide +kernel) ok55 one55
  intro k hk; rw [len58] at hk
  interval_cases k
  · exact edge58_0
  · exact edge58_1
  · exact edge58_2
  · exact edge58_3
  · exact edge58_4
  · exact edge58_5
  · exact edge58_6
  · exact edge58_7
  · exact edge58_8
  · exact edge58_9
  · exact edge58_10
  · exact edge58_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n61_0 : List Nat := eval% proposed (capsSchedule.take 61) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n61_3 : List Nat := eval% proposed (capsSchedule.take 61) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n61_6 : List Nat := eval% proposed (capsSchedule.take 61) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n61_9 : List Nat := eval% proposed (capsSchedule.take 61) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r61 : List Nat := n61_0 ++ n61_3 ++ n61_6 ++ n61_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len61 : r61.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one61 : field r61 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_0 : field r61 0 = valueAt ((capsSchedule.drop 58).take 3).reverse 0 r58 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_1 : field r61 1 = valueAt ((capsSchedule.drop 58).take 3).reverse 1 r58 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_2 : field r61 2 = valueAt ((capsSchedule.drop 58).take 3).reverse 2 r58 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_3 : field r61 3 = valueAt ((capsSchedule.drop 58).take 3).reverse 3 r58 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_4 : field r61 4 = valueAt ((capsSchedule.drop 58).take 3).reverse 4 r58 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_5 : field r61 5 = valueAt ((capsSchedule.drop 58).take 3).reverse 5 r58 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_6 : field r61 6 = valueAt ((capsSchedule.drop 58).take 3).reverse 6 r58 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_7 : field r61 7 = valueAt ((capsSchedule.drop 58).take 3).reverse 7 r58 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_8 : field r61 8 = valueAt ((capsSchedule.drop 58).take 3).reverse 8 r58 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_9 : field r61 9 = valueAt ((capsSchedule.drop 58).take 3).reverse 9 r58 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_10 : field r61 10 = valueAt ((capsSchedule.drop 58).take 3).reverse 10 r58 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge61_11 : field r61 11 = valueAt ((capsSchedule.drop 58).take 3).reverse 11 r58 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok61 : valid weight 61 r61 := by
  have shape : 58 + ((capsSchedule.drop 58).take 3).length = 61 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 58 ((capsSchedule.drop 58).take 3) r58 r61 (by decide +kernel) ok58 one58
  intro k hk; rw [len61] at hk
  interval_cases k
  · exact edge61_0
  · exact edge61_1
  · exact edge61_2
  · exact edge61_3
  · exact edge61_4
  · exact edge61_5
  · exact edge61_6
  · exact edge61_7
  · exact edge61_8
  · exact edge61_9
  · exact edge61_10
  · exact edge61_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n63_0 : List Nat := eval% proposed (capsSchedule.take 63) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n63_3 : List Nat := eval% proposed (capsSchedule.take 63) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n63_6 : List Nat := eval% proposed (capsSchedule.take 63) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n63_9 : List Nat := eval% proposed (capsSchedule.take 63) 9 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r63 : List Nat := n63_0 ++ n63_3 ++ n63_6 ++ n63_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len63 : r63.length = 12 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one63 : field r63 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_0 : field r63 0 = valueAt ((capsSchedule.drop 61).take 2).reverse 0 r61 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_1 : field r63 1 = valueAt ((capsSchedule.drop 61).take 2).reverse 1 r61 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_2 : field r63 2 = valueAt ((capsSchedule.drop 61).take 2).reverse 2 r61 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_3 : field r63 3 = valueAt ((capsSchedule.drop 61).take 2).reverse 3 r61 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_4 : field r63 4 = valueAt ((capsSchedule.drop 61).take 2).reverse 4 r61 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_5 : field r63 5 = valueAt ((capsSchedule.drop 61).take 2).reverse 5 r61 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_6 : field r63 6 = valueAt ((capsSchedule.drop 61).take 2).reverse 6 r61 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_7 : field r63 7 = valueAt ((capsSchedule.drop 61).take 2).reverse 7 r61 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_8 : field r63 8 = valueAt ((capsSchedule.drop 61).take 2).reverse 8 r61 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_9 : field r63 9 = valueAt ((capsSchedule.drop 61).take 2).reverse 9 r61 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_10 : field r63 10 = valueAt ((capsSchedule.drop 61).take 2).reverse 10 r61 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge63_11 : field r63 11 = valueAt ((capsSchedule.drop 61).take 2).reverse 11 r61 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok63 : valid weight 63 r63 := by
  have shape : 61 + ((capsSchedule.drop 61).take 2).length = 63 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 61 ((capsSchedule.drop 61).take 2) r61 r63 (by decide +kernel) ok61 one61
  intro k hk; rw [len63] at hk
  interval_cases k
  · exact edge63_0
  · exact edge63_1
  · exact edge63_2
  · exact edge63_3
  · exact edge63_4
  · exact edge63_5
  · exact edge63_6
  · exact edge63_7
  · exact edge63_8
  · exact edge63_9
  · exact edge63_10
  · exact edge63_11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n65_0 : List Nat := eval% proposed (capsSchedule.take 65) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n65_3 : List Nat := eval% proposed (capsSchedule.take 65) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n65_6 : List Nat := eval% proposed (capsSchedule.take 65) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n65_9 : List Nat := eval% proposed (capsSchedule.take 65) 9 2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r65 : List Nat := n65_0 ++ n65_3 ++ n65_6 ++ n65_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len65 : r65.length = 11 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one65 : field r65 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge65_0 : field r65 0 = valueAt ((capsSchedule.drop 63).take 2).reverse 0 r63 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge65_1 : field r65 1 = valueAt ((capsSchedule.drop 63).take 2).reverse 1 r63 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge65_2 : field r65 2 = valueAt ((capsSchedule.drop 63).take 2).reverse 2 r63 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge65_3 : field r65 3 = valueAt ((capsSchedule.drop 63).take 2).reverse 3 r63 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge65_4 : field r65 4 = valueAt ((capsSchedule.drop 63).take 2).reverse 4 r63 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge65_5 : field r65 5 = valueAt ((capsSchedule.drop 63).take 2).reverse 5 r63 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge65_6 : field r65 6 = valueAt ((capsSchedule.drop 63).take 2).reverse 6 r63 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge65_7 : field r65 7 = valueAt ((capsSchedule.drop 63).take 2).reverse 7 r63 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge65_8 : field r65 8 = valueAt ((capsSchedule.drop 63).take 2).reverse 8 r63 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge65_9 : field r65 9 = valueAt ((capsSchedule.drop 63).take 2).reverse 9 r63 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge65_10 : field r65 10 = valueAt ((capsSchedule.drop 63).take 2).reverse 10 r63 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok65 : valid weight 65 r65 := by
  have shape : 63 + ((capsSchedule.drop 63).take 2).length = 65 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 63 ((capsSchedule.drop 63).take 2) r63 r65 (by decide +kernel) ok63 one63
  intro k hk; rw [len65] at hk
  interval_cases k
  · exact edge65_0
  · exact edge65_1
  · exact edge65_2
  · exact edge65_3
  · exact edge65_4
  · exact edge65_5
  · exact edge65_6
  · exact edge65_7
  · exact edge65_8
  · exact edge65_9
  · exact edge65_10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n67_0 : List Nat := eval% proposed (capsSchedule.take 67) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n67_3 : List Nat := eval% proposed (capsSchedule.take 67) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n67_6 : List Nat := eval% proposed (capsSchedule.take 67) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n67_9 : List Nat := eval% proposed (capsSchedule.take 67) 9 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r67 : List Nat := n67_0 ++ n67_3 ++ n67_6 ++ n67_9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len67 : r67.length = 10 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one67 : field r67 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge67_0 : field r67 0 = valueAt ((capsSchedule.drop 65).take 2).reverse 0 r65 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge67_1 : field r67 1 = valueAt ((capsSchedule.drop 65).take 2).reverse 1 r65 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge67_2 : field r67 2 = valueAt ((capsSchedule.drop 65).take 2).reverse 2 r65 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge67_3 : field r67 3 = valueAt ((capsSchedule.drop 65).take 2).reverse 3 r65 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge67_4 : field r67 4 = valueAt ((capsSchedule.drop 65).take 2).reverse 4 r65 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge67_5 : field r67 5 = valueAt ((capsSchedule.drop 65).take 2).reverse 5 r65 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge67_6 : field r67 6 = valueAt ((capsSchedule.drop 65).take 2).reverse 6 r65 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge67_7 : field r67 7 = valueAt ((capsSchedule.drop 65).take 2).reverse 7 r65 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge67_8 : field r67 8 = valueAt ((capsSchedule.drop 65).take 2).reverse 8 r65 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge67_9 : field r67 9 = valueAt ((capsSchedule.drop 65).take 2).reverse 9 r65 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok67 : valid weight 67 r67 := by
  have shape : 65 + ((capsSchedule.drop 65).take 2).length = 67 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 65 ((capsSchedule.drop 65).take 2) r65 r67 (by decide +kernel) ok65 one65
  intro k hk; rw [len67] at hk
  interval_cases k
  · exact edge67_0
  · exact edge67_1
  · exact edge67_2
  · exact edge67_3
  · exact edge67_4
  · exact edge67_5
  · exact edge67_6
  · exact edge67_7
  · exact edge67_8
  · exact edge67_9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage30 : StageGood 30 := stage_from ok30 one30 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage48 : StageGood 48 := stage_from ok46 one46 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage63 : StageGood 63 := stage_from ok63 one63 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage64 : StageGood 64 := stage_from ok63 one63 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage68 : StageGood 68 := stage_from ok67 one67 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FourthSuffixBank.Cert

namespace FourthQuotientCount.DAG.Audit.CompactRoutes
open FourthQuotientCount.DAG.Audit.Data
def tableMark (i : ℕ) :=
  (if i<140 then decide ((atPrime i).Prime ∧ 7 ≤ atPrime i ∧ atPrime i ≤ 823 ∧
    (atPrime i)^4=240*weight i+1) else true) &&
  (if i<139 then decide (atPrime i < atPrime (i+1)) else true)

def primeGroup (j : ℕ) := (List.range 8).all (fun t => tableMark (8*j+t))

set_option maxRecDepth 4000 in
private def pg0 : primeGroup 0=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg1 : primeGroup 1=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg2 : primeGroup 2=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg3 : primeGroup 3=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg4 : primeGroup 4=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg5 : primeGroup 5=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg6 : primeGroup 6=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg7 : primeGroup 7=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg8 : primeGroup 8=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg9 : primeGroup 9=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg10 : primeGroup 10=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg11 : primeGroup 11=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg12 : primeGroup 12=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg13 : primeGroup 13=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg14 : primeGroup 14=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg15 : primeGroup 15=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg16 : primeGroup 16=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg17 : primeGroup 17=true := by decide +kernel
private theorem everyGroup (j : Fin 18) : primeGroup j.val=true := by
  fin_cases j
  · exact pg0
  · exact pg1
  · exact pg2
  · exact pg3
  · exact pg4
  · exact pg5
  · exact pg6
  · exact pg7
  · exact pg8
  · exact pg9
  · exact pg10
  · exact pg11
  · exact pg12
  · exact pg13
  · exact pg14
  · exact pg15
  · exact pg16
  · exact pg17

private theorem mark_ok (i : ℕ) (hi : i<140) : tableMark i=true := by
  have group := everyGroup ⟨i/8,by omega⟩
  have check := List.all_eq_true.mp group (i%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : 8*(i/8)+i%8=i := by omega
  simpa only [eq] using check

theorem primes_ok (i : ℕ) (hi : i < 140) : (atPrime i).Prime ∧ 7 ≤ atPrime i ∧
    atPrime i ≤ 823 ∧ (atPrime i)^4=240*weight i+1 := by
  have raw := (Bool.and_eq_true_iff.mp (mark_ok i hi)).1
  simpa only [if_pos hi,decide_eq_true_eq] using raw

theorem unique_primes (i : ℕ) (hi : i < 140) (j : ℕ) (hj : j < 140) (eq : atPrime i=atPrime j) : i=j := by
  have step (v : Fin 139) : atPrime v.val < atPrime (v.val+1) := by
    have raw := (Bool.and_eq_true_iff.mp (mark_ok v.val (by omega))).2
    simpa only [if_pos v.isLt,decide_eq_true_eq] using raw
  have mono : StrictMono (fun v : Fin 140 => atPrime v.val) :=
    Fin.strictMono_iff_lt_succ.mpr (fun v => step v)
  have same : (⟨i,hi⟩ : Fin 140) = ⟨j,hj⟩ := mono.injective eq
  exact congrArg Fin.val same

end FourthQuotientCount.DAG.Audit.CompactRoutes

namespace NoeMiddleCardinality
open Finset FourthQuotientCount FourthQuotientCount.DAG FourthQuotientCount.DAG.Audit.Data


set_option maxRecDepth 30000 in
private theorem p0 : Good weight ⟨30,11,1796974,3854249⟩ := FourthSuffixBank.Cert.stage30 (11,1796974,3854249) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p1 : Good weight ⟨30,12,1664574,4648883⟩ := FourthSuffixBank.Cert.stage30 (12,1664574,4648883) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p2 : Good weight ⟨30,13,1625470,5189445⟩ := FourthSuffixBank.Cert.stage30 (13,1625470,5189445) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p3 : Good weight ⟨31,12,3352395,5409670⟩ := move_good p0 31

set_option maxRecDepth 30000 in
private theorem p4 : Good weight ⟨31,13,3219995,6204304⟩ := move_good p1 31

set_option maxRecDepth 30000 in
private theorem p5 : Good weight ⟨31,12,1664574,5409670⟩ := join_good p1 p3

set_option maxRecDepth 30000 in
private theorem p6 : Good weight ⟨31,13,1625470,6204304⟩ := join_good p2 p4

set_option maxRecDepth 30000 in
private theorem p7 : Good weight ⟨32,12,3850659,5907934⟩ := move_good p0 32

set_option maxRecDepth 30000 in
private theorem p8 : Good weight ⟨32,13,3718259,7463355⟩ := move_good p5 32

set_option maxRecDepth 30000 in
private theorem p9 : Good weight ⟨32,12,1664574,5907934⟩ := join_good p5 p7

set_option maxRecDepth 30000 in
private theorem p10 : Good weight ⟨32,13,1625470,7463355⟩ := join_good p6 p8

set_option maxRecDepth 30000 in
private theorem p11 : Good weight ⟨33,12,3963164,6020439⟩ := move_good p0 33

set_option maxRecDepth 30000 in
private theorem p12 : Good weight ⟨33,13,3830764,8074124⟩ := move_good p9 33

set_option maxRecDepth 30000 in
private theorem p13 : Good weight ⟨33,12,1664574,6020439⟩ := join_good p9 p11

set_option maxRecDepth 30000 in
private theorem p14 : Good weight ⟨33,13,1625470,8074124⟩ := join_good p10 p12

set_option maxRecDepth 30000 in
private theorem p15 : Good weight ⟨34,12,4328529,6385804⟩ := move_good p0 34

set_option maxRecDepth 30000 in
private theorem p16 : Good weight ⟨34,13,4196129,8551994⟩ := move_good p13 34

set_option maxRecDepth 30000 in
private theorem p17 : Good weight ⟨34,12,1664574,6385804⟩ := join_good p13 p15

set_option maxRecDepth 30000 in
private theorem p18 : Good weight ⟨34,13,1625470,8551994⟩ := join_good p14 p16

set_option maxRecDepth 30000 in
private theorem p19 : Good weight ⟨35,12,4738273,6795548⟩ := move_good p0 35

set_option maxRecDepth 30000 in
private theorem p20 : Good weight ⟨35,13,4605873,9327103⟩ := move_good p17 35

set_option maxRecDepth 30000 in
private theorem p21 : Good weight ⟨35,12,1664574,6795548⟩ := join_good p17 p19

set_option maxRecDepth 30000 in
private theorem p22 : Good weight ⟨35,13,1625470,9327103⟩ := join_good p18 p20

set_option maxRecDepth 30000 in
private theorem p23 : Good weight ⟨36,12,5037792,7095067⟩ := move_good p0 36

set_option maxRecDepth 30000 in
private theorem p24 : Good weight ⟨36,13,4905392,10036366⟩ := move_good p21 36

set_option maxRecDepth 30000 in
private theorem p25 : Good weight ⟨36,12,1664574,7095067⟩ := join_good p21 p23

set_option maxRecDepth 30000 in
private theorem p26 : Good weight ⟨36,13,1625470,10036366⟩ := join_good p22 p24

set_option maxRecDepth 30000 in
private theorem p27 : Good weight ⟨37,12,5529245,7586520⟩ := move_good p0 37

set_option maxRecDepth 30000 in
private theorem p28 : Good weight ⟨37,13,5396845,10827338⟩ := move_good p25 37

set_option maxRecDepth 30000 in
private theorem p29 : Good weight ⟨37,12,1664574,7586520⟩ := join_good p25 p27

set_option maxRecDepth 30000 in
private theorem p30 : Good weight ⟨37,13,1625470,10827338⟩ := join_good p26 p28

set_option maxRecDepth 30000 in
private theorem p31 : Good weight ⟨38,12,6074581,8131856⟩ := move_good p0 38

set_option maxRecDepth 30000 in
private theorem p32 : Good weight ⟨38,13,5942181,11864127⟩ := move_good p29 38

set_option maxRecDepth 30000 in
private theorem p33 : Good weight ⟨38,12,1664574,8131856⟩ := join_good p29 p31

set_option maxRecDepth 30000 in
private theorem p34 : Good weight ⟨38,13,1625470,11864127⟩ := join_good p30 p32

set_option maxRecDepth 30000 in
private theorem p35 : Good weight ⟨39,12,6268987,8326262⟩ := move_good p0 39

set_option maxRecDepth 30000 in
private theorem p36 : Good weight ⟨39,13,6136587,12603869⟩ := move_good p33 39

set_option maxRecDepth 30000 in
private theorem p37 : Good weight ⟨39,12,1664574,8326262⟩ := join_good p33 p35

set_option maxRecDepth 30000 in
private theorem p38 : Good weight ⟨39,13,1625470,12603869⟩ := join_good p34 p36

set_option maxRecDepth 30000 in
private theorem p39 : Good weight ⟨40,12,7342238,9399513⟩ := move_good p0 40

set_option maxRecDepth 30000 in
private theorem p40 : Good weight ⟨40,13,7209838,13871526⟩ := move_good p37 40

set_option maxRecDepth 30000 in
private theorem p41 : Good weight ⟨40,12,1664574,9399513⟩ := join_good p37 p39

set_option maxRecDepth 30000 in
private theorem p42 : Good weight ⟨40,13,1625470,13871526⟩ := join_good p38 p40

set_option maxRecDepth 30000 in
private theorem p43 : Good weight ⟨41,12,7578174,9635449⟩ := move_good p0 41

set_option maxRecDepth 30000 in
private theorem p44 : Good weight ⟨41,13,7445774,15180713⟩ := move_good p41 41

set_option maxRecDepth 30000 in
private theorem p45 : Good weight ⟨41,12,1664574,9635449⟩ := join_good p41 p43

set_option maxRecDepth 30000 in
private theorem p46 : Good weight ⟨41,13,1625470,15180713⟩ := join_good p42 p44

set_option maxRecDepth 30000 in
private theorem p47 : Good weight ⟨42,12,8072551,10129826⟩ := move_good p0 42

set_option maxRecDepth 30000 in
private theorem p48 : Good weight ⟨42,13,7940151,15911026⟩ := move_good p45 42

set_option maxRecDepth 30000 in
private theorem p49 : Good weight ⟨42,12,1664574,10129826⟩ := join_good p45 p47

set_option maxRecDepth 30000 in
private theorem p50 : Good weight ⟨42,13,1625470,15911026⟩ := join_good p46 p48

set_option maxRecDepth 30000 in
private theorem p51 : Good weight ⟨43,12,8331304,10388579⟩ := move_good p0 43

set_option maxRecDepth 30000 in
private theorem p52 : Good weight ⟨43,13,8198904,16664156⟩ := move_good p49 43

set_option maxRecDepth 30000 in
private theorem p53 : Good weight ⟨43,12,1664574,10388579⟩ := join_good p49 p51

set_option maxRecDepth 30000 in
private theorem p54 : Good weight ⟨43,13,1625470,16664156⟩ := join_good p50 p52

set_option maxRecDepth 30000 in
private theorem p55 : Good weight ⟨44,12,10055805,12113080⟩ := move_good p0 44

set_option maxRecDepth 30000 in
private theorem p56 : Good weight ⟨44,13,9923405,18647410⟩ := move_good p53 44

set_option maxRecDepth 30000 in
private theorem p57 : Good weight ⟨44,12,1664574,12113080⟩ := join_good p53 p55

set_option maxRecDepth 30000 in
private theorem p58 : Good weight ⟨44,13,1625470,18647410⟩ := join_good p54 p56

set_option maxRecDepth 30000 in
private theorem p59 : Good weight ⟨45,12,12101030,14158305⟩ := move_good p0 45

set_option maxRecDepth 30000 in
private theorem p60 : Good weight ⟨45,13,11968630,22417136⟩ := move_good p57 45

set_option maxRecDepth 30000 in
private theorem p61 : Good weight ⟨45,12,1664574,14158305⟩ := join_good p57 p59

set_option maxRecDepth 30000 in
private theorem p62 : Good weight ⟨45,13,1625470,22417136⟩ := join_good p58 p60

set_option maxRecDepth 30000 in
private theorem p63 : Good weight ⟨46,12,12860465,14917740⟩ := move_good p0 46

set_option maxRecDepth 30000 in
private theorem p64 : Good weight ⟨46,13,12728065,25221796⟩ := move_good p61 46

set_option maxRecDepth 30000 in
private theorem p65 : Good weight ⟨46,12,1664574,14917740⟩ := join_good p61 p63

set_option maxRecDepth 30000 in
private theorem p66 : Good weight ⟨46,13,1625470,25221796⟩ := join_good p62 p64

set_option maxRecDepth 30000 in
private theorem p67 : Good weight ⟨47,12,13255551,15312826⟩ := move_good p0 47

set_option maxRecDepth 30000 in
private theorem p68 : Good weight ⟨47,13,13123151,26376317⟩ := move_good p65 47

set_option maxRecDepth 30000 in
private theorem p69 : Good weight ⟨47,12,1664574,15312826⟩ := join_good p65 p67

set_option maxRecDepth 30000 in
private theorem p70 : Good weight ⟨47,13,1625470,26376317⟩ := join_good p66 p68

set_option maxRecDepth 30000 in
private theorem p71 : Good weight ⟨48,12,14077372,16134647⟩ := move_good p0 48

set_option maxRecDepth 30000 in
private theorem p72 : Good weight ⟨48,13,13944972,27593224⟩ := move_good p69 48

set_option maxRecDepth 30000 in
private theorem p73 : Good weight ⟨48,11,1796974,56131326⟩ := FourthSuffixBank.Cert.stage48 (11,1796974,56131326) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p74 : Good weight ⟨48,11,1796974,56131326⟩ := join_good p0 p73

set_option maxRecDepth 30000 in
private theorem p75 : Good weight ⟨48,12,1664574,16134647⟩ := join_good p69 p71

set_option maxRecDepth 30000 in
private theorem p76 : Good weight ⟨48,13,1625470,27593224⟩ := join_good p70 p72

set_option maxRecDepth 30000 in
private theorem p77 : Good weight ⟨49,12,15392010,69726362⟩ := move_good p74 49

set_option maxRecDepth 30000 in
private theorem p78 : Good weight ⟨49,13,15259610,29729683⟩ := move_good p75 49

set_option maxRecDepth 30000 in
private theorem p79 : Good weight ⟨49,12,1664574,69726362⟩ := join_good p75 p77

set_option maxRecDepth 30000 in
private theorem p80 : Good weight ⟨49,13,1625470,29729683⟩ := join_good p76 p78

set_option maxRecDepth 30000 in
private theorem p81 : Good weight ⟨50,12,15852818,70187170⟩ := move_good p74 50

set_option maxRecDepth 30000 in
private theorem p82 : Good weight ⟨50,13,15720418,83782206⟩ := move_good p79 50

set_option maxRecDepth 30000 in
private theorem p83 : Good weight ⟨50,12,1664574,70187170⟩ := join_good p79 p81

set_option maxRecDepth 30000 in
private theorem p84 : Good weight ⟨50,13,1625470,83782206⟩ := join_good p80 p82

set_option maxRecDepth 30000 in
private theorem p85 : Good weight ⟨51,12,18334999,72669351⟩ := move_good p74 51

set_option maxRecDepth 30000 in
private theorem p86 : Good weight ⟨51,13,18202599,86725195⟩ := move_good p83 51

set_option maxRecDepth 30000 in
private theorem p87 : Good weight ⟨51,12,1664574,72669351⟩ := join_good p83 p85

set_option maxRecDepth 30000 in
private theorem p88 : Good weight ⟨51,13,1625470,86725195⟩ := join_good p84 p86

set_option maxRecDepth 30000 in
private theorem p89 : Good weight ⟨52,12,19973934,74308286⟩ := move_good p74 52

set_option maxRecDepth 30000 in
private theorem p90 : Good weight ⟨52,13,19841534,90846311⟩ := move_good p87 52

set_option maxRecDepth 30000 in
private theorem p91 : Good weight ⟨52,12,1664574,74308286⟩ := join_good p87 p89

set_option maxRecDepth 30000 in
private theorem p92 : Good weight ⟨52,13,1625470,90846311⟩ := join_good p88 p90

set_option maxRecDepth 30000 in
private theorem p93 : Good weight ⟨53,12,21731768,76066120⟩ := move_good p74 53

set_option maxRecDepth 30000 in
private theorem p94 : Good weight ⟨53,13,21599368,94243080⟩ := move_good p91 53

set_option maxRecDepth 30000 in
private theorem p95 : Good weight ⟨53,12,1664574,76066120⟩ := join_good p91 p93

set_option maxRecDepth 30000 in
private theorem p96 : Good weight ⟨53,13,1625470,94243080⟩ := join_good p92 p94

set_option maxRecDepth 30000 in
private theorem p97 : Good weight ⟨54,12,23614117,77948469⟩ := move_good p74 54

set_option maxRecDepth 30000 in
private theorem p98 : Good weight ⟨54,13,23481717,97883263⟩ := move_good p95 54

set_option maxRecDepth 30000 in
private theorem p99 : Good weight ⟨54,12,1664574,77948469⟩ := join_good p95 p97

set_option maxRecDepth 30000 in
private theorem p100 : Good weight ⟨54,13,1625470,97883263⟩ := join_good p96 p98

set_option maxRecDepth 30000 in
private theorem p101 : Good weight ⟨55,12,24270226,78604578⟩ := move_good p74 55

set_option maxRecDepth 30000 in
private theorem p102 : Good weight ⟨55,13,24137826,100421721⟩ := move_good p99 55

set_option maxRecDepth 30000 in
private theorem p103 : Good weight ⟨55,12,1664574,78604578⟩ := join_good p99 p101

set_option maxRecDepth 30000 in
private theorem p104 : Good weight ⟨55,13,1625470,100421721⟩ := join_good p100 p102

set_option maxRecDepth 30000 in
private theorem p105 : Good weight ⟨56,12,26327555,80661907⟩ := move_good p74 56

set_option maxRecDepth 30000 in
private theorem p106 : Good weight ⟨56,13,26195155,103135159⟩ := move_good p103 56

set_option maxRecDepth 30000 in
private theorem p107 : Good weight ⟨56,12,1664574,80661907⟩ := join_good p103 p105

set_option maxRecDepth 30000 in
private theorem p108 : Good weight ⟨56,13,1625470,103135159⟩ := join_good p104 p106

set_option maxRecDepth 30000 in
private theorem p109 : Good weight ⟨57,12,27775472,82109824⟩ := move_good p74 57

set_option maxRecDepth 30000 in
private theorem p110 : Good weight ⟨57,13,27643072,106640405⟩ := move_good p107 57

set_option maxRecDepth 30000 in
private theorem p111 : Good weight ⟨57,12,1664574,82109824⟩ := join_good p107 p109

set_option maxRecDepth 30000 in
private theorem p112 : Good weight ⟨57,13,1625470,106640405⟩ := join_good p108 p110

set_option maxRecDepth 30000 in
private theorem p113 : Good weight ⟨58,12,28523007,82857359⟩ := move_good p74 58

set_option maxRecDepth 30000 in
private theorem p114 : Good weight ⟨58,13,28390607,108835857⟩ := move_good p111 58

set_option maxRecDepth 30000 in
private theorem p115 : Good weight ⟨58,12,1664574,82857359⟩ := join_good p111 p113

set_option maxRecDepth 30000 in
private theorem p116 : Good weight ⟨58,13,1625470,108835857⟩ := join_good p112 p114

set_option maxRecDepth 30000 in
private theorem p117 : Good weight ⟨59,12,32505519,86839871⟩ := move_good p74 59

set_option maxRecDepth 30000 in
private theorem p118 : Good weight ⟨59,13,32373119,113565904⟩ := move_good p115 59

set_option maxRecDepth 30000 in
private theorem p119 : Good weight ⟨59,12,1664574,86839871⟩ := join_good p115 p117

set_option maxRecDepth 30000 in
private theorem p120 : Good weight ⟨59,13,1625470,113565904⟩ := join_good p116 p118

set_option maxRecDepth 30000 in
private theorem p121 : Good weight ⟨60,12,38808949,93143301⟩ := move_good p74 60

set_option maxRecDepth 30000 in
private theorem p122 : Good weight ⟨60,13,38676549,123851846⟩ := move_good p119 60

set_option maxRecDepth 30000 in
private theorem p123 : Good weight ⟨60,12,1664574,93143301⟩ := join_good p119 p121

set_option maxRecDepth 30000 in
private theorem p124 : Good weight ⟨60,13,1625470,123851846⟩ := join_good p120 p122

set_option maxRecDepth 30000 in
private theorem p125 : Good weight ⟨61,12,40775940,95110292⟩ := move_good p74 61

set_option maxRecDepth 30000 in
private theorem p126 : Good weight ⟨61,13,40643540,132122267⟩ := move_good p123 61

set_option maxRecDepth 30000 in
private theorem p127 : Good weight ⟨61,12,1664574,95110292⟩ := join_good p123 p125

set_option maxRecDepth 30000 in
private theorem p128 : Good weight ⟨61,13,1625470,132122267⟩ := join_good p124 p126

set_option maxRecDepth 30000 in
private theorem p129 : Good weight ⟨62,12,41788328,96122680⟩ := move_good p74 62

set_option maxRecDepth 30000 in
private theorem p130 : Good weight ⟨62,13,41655928,135101646⟩ := move_good p127 62

set_option maxRecDepth 30000 in
private theorem p131 : Good weight ⟨62,12,1664574,96122680⟩ := join_good p127 p129

set_option maxRecDepth 30000 in
private theorem p132 : Good weight ⟨62,13,1625470,135101646⟩ := join_good p128 p130

set_option maxRecDepth 30000 in
private theorem p133 : Good weight ⟨63,12,43872137,98206489⟩ := move_good p74 63

set_option maxRecDepth 30000 in
private theorem p134 : Good weight ⟨63,13,43739737,138197843⟩ := move_good p131 63

set_option maxRecDepth 30000 in
private theorem p135 : Good weight ⟨63,10,2094317,185392425⟩ := FourthSuffixBank.Cert.stage63 (10,2094317,185392425) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p136 : Good weight ⟨63,12,1664574,98206489⟩ := join_good p131 p133

set_option maxRecDepth 30000 in
private theorem p137 : Good weight ⟨63,13,1625470,138197843⟩ := join_good p132 p134

set_option maxRecDepth 30000 in
private theorem p138 : Good weight ⟨64,11,52109370,235407478⟩ := move_good p135 64

set_option maxRecDepth 30000 in
private theorem p139 : Good weight ⟨64,12,51812027,106146379⟩ := move_good p74 64

set_option maxRecDepth 30000 in
private theorem p140 : Good weight ⟨64,13,51679627,148221542⟩ := move_good p136 64

set_option maxRecDepth 30000 in
private theorem p141 : Good weight ⟨64,9,4125174,166658874⟩ := FourthSuffixBank.Cert.stage64 (9,4125174,166658874) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p142 : Good weight ⟨64,11,1796974,235407478⟩ := join_good p74 p138

set_option maxRecDepth 30000 in
private theorem p143 : Good weight ⟨64,12,1664574,106146379⟩ := join_good p136 p139

set_option maxRecDepth 30000 in
private theorem p144 : Good weight ⟨64,13,1625470,148221542⟩ := join_good p137 p140

set_option maxRecDepth 30000 in
private theorem p145 : Good weight ⟨65,10,57866498,220400198⟩ := move_good p141 65

set_option maxRecDepth 30000 in
private theorem p146 : Good weight ⟨65,11,55835641,239133749⟩ := move_good p135 65

set_option maxRecDepth 30000 in
private theorem p147 : Good weight ⟨65,12,55538298,289148802⟩ := move_good p142 65

set_option maxRecDepth 30000 in
private theorem p148 : Good weight ⟨65,13,55405898,159887703⟩ := move_good p143 65

set_option maxRecDepth 30000 in
private theorem p149 : Good weight ⟨65,10,2094317,220400198⟩ := join_good p135 p145

set_option maxRecDepth 30000 in
private theorem p150 : Good weight ⟨65,11,1796974,239133749⟩ := join_good p142 p146

set_option maxRecDepth 30000 in
private theorem p151 : Good weight ⟨65,12,1664574,289148802⟩ := join_good p143 p147

set_option maxRecDepth 30000 in
private theorem p152 : Good weight ⟨65,13,1625470,159887703⟩ := join_good p144 p148

set_option maxRecDepth 30000 in
private theorem p153 : Good weight ⟨66,10,64534871,227068571⟩ := move_good p141 66

set_option maxRecDepth 30000 in
private theorem p154 : Good weight ⟨66,11,62504014,280809895⟩ := move_good p149 66

set_option maxRecDepth 30000 in
private theorem p155 : Good weight ⟨66,12,62206671,299543446⟩ := move_good p150 66

set_option maxRecDepth 30000 in
private theorem p156 : Good weight ⟨66,13,62074271,349558499⟩ := move_good p151 66

set_option maxRecDepth 30000 in
private theorem p157 : Good weight ⟨66,10,2094317,227068571⟩ := join_good p149 p153

set_option maxRecDepth 30000 in
private theorem p158 : Good weight ⟨66,11,1796974,280809895⟩ := join_good p150 p154

set_option maxRecDepth 30000 in
private theorem p159 : Good weight ⟨66,12,1664574,299543446⟩ := join_good p151 p155

set_option maxRecDepth 30000 in
private theorem p160 : Good weight ⟨66,13,1625470,349558499⟩ := join_good p152 p156

set_option maxRecDepth 30000 in
private theorem p161 : Good weight ⟨67,10,65939689,228473389⟩ := move_good p141 67

set_option maxRecDepth 30000 in
private theorem p162 : Good weight ⟨67,11,63908832,288883086⟩ := move_good p157 67

set_option maxRecDepth 30000 in
private theorem p163 : Good weight ⟨67,12,63611489,342624410⟩ := move_good p158 67

set_option maxRecDepth 30000 in
private theorem p164 : Good weight ⟨67,13,63479089,361357961⟩ := move_good p159 67

set_option maxRecDepth 30000 in
private theorem p165 : Good weight ⟨67,10,2094317,228473389⟩ := join_good p157 p161

set_option maxRecDepth 30000 in
private theorem p166 : Good weight ⟨67,11,1796974,288883086⟩ := join_good p158 p162

set_option maxRecDepth 30000 in
private theorem p167 : Good weight ⟨67,12,1664574,342624410⟩ := join_good p159 p163

set_option maxRecDepth 30000 in
private theorem p168 : Good weight ⟨67,13,1625470,361357961⟩ := join_good p160 p164

set_option maxRecDepth 30000 in
private theorem p169 : Good weight ⟨68,10,68822686,231356386⟩ := move_good p141 68

set_option maxRecDepth 30000 in
private theorem p170 : Good weight ⟨68,11,66791829,293170901⟩ := move_good p165 68

set_option maxRecDepth 30000 in
private theorem p171 : Good weight ⟨68,12,66494486,353580598⟩ := move_good p166 68

set_option maxRecDepth 30000 in
private theorem p172 : Good weight ⟨68,13,66362086,407321922⟩ := move_good p167 68

set_option maxRecDepth 30000 in
private theorem p173 : Good weight ⟨68,8,15976560,161551146⟩ := FourthSuffixBank.Cert.stage68 (8,15976560,161551146) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p174 : Good weight ⟨68,10,2094317,231356386⟩ := join_good p165 p169

set_option maxRecDepth 30000 in
private theorem p175 : Good weight ⟨68,11,1796974,293170901⟩ := join_good p166 p170

set_option maxRecDepth 30000 in
private theorem p176 : Good weight ⟨68,12,1664574,353580598⟩ := join_good p167 p171

set_option maxRecDepth 30000 in
private theorem p177 : Good weight ⟨68,13,1625470,407321922⟩ := join_good p168 p172

set_option maxRecDepth 30000 in
private theorem p178 : Good weight ⟨69,9,85186194,230760780⟩ := move_good p173 69

set_option maxRecDepth 30000 in
private theorem p179 : Good weight ⟨69,10,73334808,235868508⟩ := move_good p141 69

set_option maxRecDepth 30000 in
private theorem p180 : Good weight ⟨69,11,71303951,300566020⟩ := move_good p174 69

set_option maxRecDepth 30000 in
private theorem p181 : Good weight ⟨69,12,71006608,362380535⟩ := move_good p175 69

set_option maxRecDepth 30000 in
private theorem p182 : Good weight ⟨69,13,70874208,422790232⟩ := move_good p176 69

set_option maxRecDepth 30000 in
private theorem p183 : Good weight ⟨69,9,4125174,230760780⟩ := join_good p141 p178

set_option maxRecDepth 30000 in
private theorem p184 : Good weight ⟨69,10,2094317,235868508⟩ := join_good p174 p179

set_option maxRecDepth 30000 in
private theorem p185 : Good weight ⟨69,11,1796974,300566020⟩ := join_good p175 p180

set_option maxRecDepth 30000 in
private theorem p186 : Good weight ⟨69,12,1664574,362380535⟩ := join_good p176 p181

set_option maxRecDepth 30000 in
private theorem p187 : Good weight ⟨69,13,1625470,422790232⟩ := join_good p177 p182

set_option maxRecDepth 30000 in
private theorem p188 : Good weight ⟨70,9,91564588,237139174⟩ := move_good p173 70

set_option maxRecDepth 30000 in
private theorem p189 : Good weight ⟨70,10,79713202,306348808⟩ := move_good p183 70

set_option maxRecDepth 30000 in
private theorem p190 : Good weight ⟨70,11,77682345,311456536⟩ := move_good p184 70

set_option maxRecDepth 30000 in
private theorem p191 : Good weight ⟨70,12,77385002,376154048⟩ := move_good p185 70

set_option maxRecDepth 30000 in
private theorem p192 : Good weight ⟨70,13,77252602,437968563⟩ := move_good p186 70

set_option maxRecDepth 30000 in
private theorem p193 : Good weight ⟨70,9,4125174,237139174⟩ := join_good p183 p188

set_option maxRecDepth 30000 in
private theorem p194 : Good weight ⟨70,10,2094317,306348808⟩ := join_good p184 p189

set_option maxRecDepth 30000 in
private theorem p195 : Good weight ⟨70,11,1796974,311456536⟩ := join_good p185 p190

set_option maxRecDepth 30000 in
private theorem p196 : Good weight ⟨70,12,1664574,376154048⟩ := join_good p186 p191

set_option maxRecDepth 30000 in
private theorem p197 : Good weight ⟨70,13,1625470,437968563⟩ := join_good p187 p192

set_option maxRecDepth 30000 in
private theorem p198 : Good weight ⟨71,9,96630221,242204807⟩ := move_good p173 71

set_option maxRecDepth 30000 in
private theorem p199 : Good weight ⟨71,10,84778835,317792835⟩ := move_good p193 71

set_option maxRecDepth 30000 in
private theorem p200 : Good weight ⟨71,11,82747978,387002469⟩ := move_good p194 71

set_option maxRecDepth 30000 in
private theorem p201 : Good weight ⟨71,12,82450635,392110197⟩ := move_good p195 71

set_option maxRecDepth 30000 in
private theorem p202 : Good weight ⟨71,13,82318235,456807709⟩ := move_good p196 71

set_option maxRecDepth 30000 in
private theorem p203 : Good weight ⟨71,9,4125174,242204807⟩ := join_good p193 p198

set_option maxRecDepth 30000 in
private theorem p204 : Good weight ⟨71,10,2094317,317792835⟩ := join_good p194 p199

set_option maxRecDepth 30000 in
private theorem p205 : Good weight ⟨71,11,1796974,387002469⟩ := join_good p195 p200

set_option maxRecDepth 30000 in
private theorem p206 : Good weight ⟨71,12,1664574,392110197⟩ := join_good p196 p201

set_option maxRecDepth 30000 in
private theorem p207 : Good weight ⟨71,13,1625470,456807709⟩ := join_good p197 p202

set_option maxRecDepth 30000 in
private theorem p208 : Good weight ⟨72,9,101946297,247520883⟩ := move_good p173 72

set_option maxRecDepth 30000 in
private theorem p209 : Good weight ⟨72,10,90094911,328174544⟩ := move_good p203 72

set_option maxRecDepth 30000 in
private theorem p210 : Good weight ⟨72,11,88064054,403762572⟩ := move_good p204 72

set_option maxRecDepth 30000 in
private theorem p211 : Good weight ⟨72,12,87766711,472972206⟩ := move_good p205 72

set_option maxRecDepth 30000 in
private theorem p212 : Good weight ⟨72,13,87634311,478079934⟩ := move_good p206 72

set_option maxRecDepth 30000 in
private theorem p213 : Good weight ⟨72,9,4125174,247520883⟩ := join_good p203 p208

set_option maxRecDepth 30000 in
private theorem p214 : Good weight ⟨72,10,2094317,328174544⟩ := join_good p204 p209

set_option maxRecDepth 30000 in
private theorem p215 : Good weight ⟨72,11,1796974,403762572⟩ := join_good p205 p210

set_option maxRecDepth 30000 in
private theorem p216 : Good weight ⟨72,12,1664574,472972206⟩ := join_good p206 p211

set_option maxRecDepth 30000 in
private theorem p217 : Good weight ⟨72,13,1625470,478079934⟩ := join_good p207 p212

set_option maxRecDepth 30000 in
private theorem p218 : Good weight ⟨73,9,105633488,251208074⟩ := move_good p173 73

set_option maxRecDepth 30000 in
private theorem p219 : Good weight ⟨73,10,93782102,337177811⟩ := move_good p213 73

set_option maxRecDepth 30000 in
private theorem p220 : Good weight ⟨73,11,91751245,417831472⟩ := move_good p214 73

set_option maxRecDepth 30000 in
private theorem p221 : Good weight ⟨73,12,91453902,493419500⟩ := move_good p215 73

set_option maxRecDepth 30000 in
private theorem p222 : Good weight ⟨73,13,91321502,562629134⟩ := move_good p216 73

set_option maxRecDepth 30000 in
private theorem p223 : Good weight ⟨73,9,4125174,251208074⟩ := join_good p213 p218

set_option maxRecDepth 30000 in
private theorem p224 : Good weight ⟨73,10,2094317,337177811⟩ := join_good p214 p219

set_option maxRecDepth 30000 in
private theorem p225 : Good weight ⟨73,11,1796974,417831472⟩ := join_good p215 p220

set_option maxRecDepth 30000 in
private theorem p226 : Good weight ⟨73,12,1664574,493419500⟩ := join_good p216 p221

set_option maxRecDepth 30000 in
private theorem p227 : Good weight ⟨73,13,1625470,562629134⟩ := join_good p217 p222

set_option maxRecDepth 30000 in
private theorem p228 : Good weight ⟨74,9,111385081,256959667⟩ := move_good p173 74

set_option maxRecDepth 30000 in
private theorem p229 : Good weight ⟨74,10,99533695,346616595⟩ := move_good p223 74

set_option maxRecDepth 30000 in
private theorem p230 : Good weight ⟨74,11,97502838,432586332⟩ := move_good p224 74

set_option maxRecDepth 30000 in
private theorem p231 : Good weight ⟨74,12,97205495,513239993⟩ := move_good p225 74

set_option maxRecDepth 30000 in
private theorem p232 : Good weight ⟨74,13,97073095,588828021⟩ := move_good p226 74

set_option maxRecDepth 30000 in
private theorem p233 : Good weight ⟨74,9,4125174,256959667⟩ := join_good p223 p228

set_option maxRecDepth 30000 in
private theorem p234 : Good weight ⟨74,10,2094317,346616595⟩ := join_good p224 p229

set_option maxRecDepth 30000 in
private theorem p235 : Good weight ⟨74,11,1796974,432586332⟩ := join_good p225 p230

set_option maxRecDepth 30000 in
private theorem p236 : Good weight ⟨74,12,1664574,513239993⟩ := join_good p226 p231

set_option maxRecDepth 30000 in
private theorem p237 : Good weight ⟨74,13,1625470,588828021⟩ := join_good p227 p232

set_option maxRecDepth 30000 in
private theorem p238 : Good weight ⟨75,9,119479047,265053633⟩ := move_good p173 75

set_option maxRecDepth 30000 in
private theorem p239 : Good weight ⟨75,10,107627661,360462154⟩ := move_good p233 75

set_option maxRecDepth 30000 in
private theorem p240 : Good weight ⟨75,11,105596804,450119082⟩ := move_good p234 75

set_option maxRecDepth 30000 in
private theorem p241 : Good weight ⟨75,12,105299461,536088819⟩ := move_good p235 75

set_option maxRecDepth 30000 in
private theorem p242 : Good weight ⟨75,13,105167061,616742480⟩ := move_good p236 75

set_option maxRecDepth 30000 in
private theorem p243 : Good weight ⟨75,9,4125174,265053633⟩ := join_good p233 p238

set_option maxRecDepth 30000 in
private theorem p244 : Good weight ⟨75,10,2094317,360462154⟩ := join_good p234 p239

set_option maxRecDepth 30000 in
private theorem p245 : Good weight ⟨75,11,1796974,450119082⟩ := join_good p235 p240

set_option maxRecDepth 30000 in
private theorem p246 : Good weight ⟨75,12,1664574,536088819⟩ := join_good p236 p241

set_option maxRecDepth 30000 in
private theorem p247 : Good weight ⟨75,13,1625470,616742480⟩ := join_good p237 p242

set_option maxRecDepth 30000 in
private theorem p248 : Good weight ⟨76,9,123713900,269288486⟩ := move_good p173 76

set_option maxRecDepth 30000 in
private theorem p249 : Good weight ⟨76,10,111862514,372790973⟩ := move_good p243 76

set_option maxRecDepth 30000 in
private theorem p250 : Good weight ⟨76,11,109831657,468199494⟩ := move_good p244 76

set_option maxRecDepth 30000 in
private theorem p251 : Good weight ⟨76,12,109534314,557856422⟩ := move_good p245 76

set_option maxRecDepth 30000 in
private theorem p252 : Good weight ⟨76,13,109401914,643826159⟩ := move_good p246 76

set_option maxRecDepth 30000 in
private theorem p253 : Good weight ⟨76,9,4125174,269288486⟩ := join_good p243 p248

set_option maxRecDepth 30000 in
private theorem p254 : Good weight ⟨76,10,2094317,372790973⟩ := join_good p244 p249

set_option maxRecDepth 30000 in
private theorem p255 : Good weight ⟨76,11,1796974,468199494⟩ := join_good p245 p250

set_option maxRecDepth 30000 in
private theorem p256 : Good weight ⟨76,12,1664574,557856422⟩ := join_good p246 p251

set_option maxRecDepth 30000 in
private theorem p257 : Good weight ⟨76,13,1625470,643826159⟩ := join_good p247 p252

set_option maxRecDepth 30000 in
private theorem p258 : Good weight ⟨77,9,132572114,278146700⟩ := move_good p173 77

set_option maxRecDepth 30000 in
private theorem p259 : Good weight ⟨77,10,120720728,385884040⟩ := move_good p253 77

set_option maxRecDepth 30000 in
private theorem p260 : Good weight ⟨77,11,118689871,489386527⟩ := move_good p254 77

set_option maxRecDepth 30000 in
private theorem p261 : Good weight ⟨77,12,118392528,584795048⟩ := move_good p255 77

set_option maxRecDepth 30000 in
private theorem p262 : Good weight ⟨77,13,118260128,674451976⟩ := move_good p256 77

set_option maxRecDepth 30000 in
private theorem p263 : Good weight ⟨77,9,4125174,278146700⟩ := join_good p253 p258

set_option maxRecDepth 30000 in
private theorem p264 : Good weight ⟨77,10,2094317,385884040⟩ := join_good p254 p259

set_option maxRecDepth 30000 in
private theorem p265 : Good weight ⟨77,11,1796974,489386527⟩ := join_good p255 p260

set_option maxRecDepth 30000 in
private theorem p266 : Good weight ⟨77,12,1664574,584795048⟩ := join_good p256 p261

set_option maxRecDepth 30000 in
private theorem p267 : Good weight ⟨77,13,1625470,674451976⟩ := join_good p257 p262

set_option maxRecDepth 30000 in
private theorem p268 : Good weight ⟨78,9,144400163,289974749⟩ := move_good p173 78

set_option maxRecDepth 30000 in
private theorem p269 : Good weight ⟨78,10,132548777,406570303⟩ := move_good p263 78

set_option maxRecDepth 30000 in
private theorem p270 : Good weight ⟨78,11,130517920,514307643⟩ := move_good p264 78

set_option maxRecDepth 30000 in
private theorem p271 : Good weight ⟨78,12,130220577,617810130⟩ := move_good p265 78

set_option maxRecDepth 30000 in
private theorem p272 : Good weight ⟨78,13,130088177,713218651⟩ := move_good p266 78

set_option maxRecDepth 30000 in
private theorem p273 : Good weight ⟨78,9,4125174,289974749⟩ := join_good p263 p268

set_option maxRecDepth 30000 in
private theorem p274 : Good weight ⟨78,10,2094317,406570303⟩ := join_good p264 p269

set_option maxRecDepth 30000 in
private theorem p275 : Good weight ⟨78,11,1796974,514307643⟩ := join_good p265 p270

set_option maxRecDepth 30000 in
private theorem p276 : Good weight ⟨78,12,1664574,617810130⟩ := join_good p266 p271

set_option maxRecDepth 30000 in
private theorem p277 : Good weight ⟨78,13,1625470,713218651⟩ := join_good p267 p272

set_option maxRecDepth 30000 in
private theorem p278 : Good weight ⟨79,9,146869777,292444363⟩ := move_good p173 79

set_option maxRecDepth 30000 in
private theorem p279 : Good weight ⟨79,10,135018391,420867966⟩ := move_good p273 79

set_option maxRecDepth 30000 in
private theorem p280 : Good weight ⟨79,11,132987534,537463520⟩ := move_good p274 79

set_option maxRecDepth 30000 in
private theorem p281 : Good weight ⟨79,12,132690191,645200860⟩ := move_good p275 79

set_option maxRecDepth 30000 in
private theorem p282 : Good weight ⟨79,13,132557791,748703347⟩ := move_good p276 79

set_option maxRecDepth 30000 in
private theorem p283 : Good weight ⟨79,9,4125174,292444363⟩ := join_good p273 p278

set_option maxRecDepth 30000 in
private theorem p284 : Good weight ⟨79,10,2094317,420867966⟩ := join_good p274 p279

set_option maxRecDepth 30000 in
private theorem p285 : Good weight ⟨79,11,1796974,537463520⟩ := join_good p275 p280

set_option maxRecDepth 30000 in
private theorem p286 : Good weight ⟨79,12,1664574,645200860⟩ := join_good p276 p281

set_option maxRecDepth 30000 in
private theorem p287 : Good weight ⟨79,13,1625470,748703347⟩ := join_good p277 p282

set_option maxRecDepth 30000 in
private theorem p288 : Good weight ⟨80,9,159756348,305330934⟩ := move_good p173 80

set_option maxRecDepth 30000 in
private theorem p289 : Good weight ⟨80,10,147904962,436224151⟩ := move_good p283 80

set_option maxRecDepth 30000 in
private theorem p290 : Good weight ⟨80,11,145874105,564647754⟩ := move_good p284 80

set_option maxRecDepth 30000 in
private theorem p291 : Good weight ⟨80,12,145576762,681243308⟩ := move_good p285 80

set_option maxRecDepth 30000 in
private theorem p292 : Good weight ⟨80,13,145444362,788980648⟩ := move_good p286 80

set_option maxRecDepth 30000 in
private theorem p293 : Good weight ⟨80,9,4125174,305330934⟩ := join_good p283 p288

set_option maxRecDepth 30000 in
private theorem p294 : Good weight ⟨80,10,2094317,436224151⟩ := join_good p284 p289

set_option maxRecDepth 30000 in
private theorem p295 : Good weight ⟨80,11,1796974,564647754⟩ := join_good p285 p290

set_option maxRecDepth 30000 in
private theorem p296 : Good weight ⟨80,12,1664574,681243308⟩ := join_good p286 p291

set_option maxRecDepth 30000 in
private theorem p297 : Good weight ⟨80,13,1625470,788980648⟩ := join_good p287 p292

set_option maxRecDepth 30000 in
private theorem p298 : Good weight ⟨81,9,162443748,308018334⟩ := move_good p173 81

set_option maxRecDepth 30000 in
private theorem p299 : Good weight ⟨81,10,150592362,451798122⟩ := move_good p293 81

set_option maxRecDepth 30000 in
private theorem p300 : Good weight ⟨81,11,148561505,582691339⟩ := move_good p294 81

set_option maxRecDepth 30000 in
private theorem p301 : Good weight ⟨81,12,148264162,711114942⟩ := move_good p295 81

set_option maxRecDepth 30000 in
private theorem p302 : Good weight ⟨81,13,148131762,827710496⟩ := move_good p296 81

set_option maxRecDepth 30000 in
private theorem p303 : Good weight ⟨81,9,4125174,308018334⟩ := join_good p293 p298

set_option maxRecDepth 30000 in
private theorem p304 : Good weight ⟨81,10,2094317,451798122⟩ := join_good p294 p299

set_option maxRecDepth 30000 in
private theorem p305 : Good weight ⟨81,11,1796974,582691339⟩ := join_good p295 p300

set_option maxRecDepth 30000 in
private theorem p306 : Good weight ⟨81,12,1664574,711114942⟩ := join_good p296 p301

set_option maxRecDepth 30000 in
private theorem p307 : Good weight ⟨81,13,1625470,827710496⟩ := join_good p297 p302

set_option maxRecDepth 30000 in
private theorem p308 : Good weight ⟨82,9,170732326,316306912⟩ := move_good p173 82

set_option maxRecDepth 30000 in
private theorem p309 : Good weight ⟨82,10,158880940,462774100⟩ := move_good p303 82

set_option maxRecDepth 30000 in
private theorem p310 : Good weight ⟨82,11,156850083,606553888⟩ := move_good p304 82

set_option maxRecDepth 30000 in
private theorem p311 : Good weight ⟨82,12,156552740,737447105⟩ := move_good p305 82

set_option maxRecDepth 30000 in
private theorem p312 : Good weight ⟨82,13,156420340,865870708⟩ := move_good p306 82

set_option maxRecDepth 30000 in
private theorem p313 : Good weight ⟨82,9,4125174,316306912⟩ := join_good p303 p308

set_option maxRecDepth 30000 in
private theorem p314 : Good weight ⟨82,10,2094317,462774100⟩ := join_good p304 p309

set_option maxRecDepth 30000 in
private theorem p315 : Good weight ⟨82,11,1796974,606553888⟩ := join_good p305 p310

set_option maxRecDepth 30000 in
private theorem p316 : Good weight ⟨82,12,1664574,737447105⟩ := join_good p306 p311

set_option maxRecDepth 30000 in
private theorem p317 : Good weight ⟨82,13,1625470,865870708⟩ := join_good p307 p312

set_option maxRecDepth 30000 in
private theorem p318 : Good weight ⟨83,9,176450185,322024771⟩ := move_good p173 83

set_option maxRecDepth 30000 in
private theorem p319 : Good weight ⟨83,10,164598799,476780537⟩ := move_good p313 83

set_option maxRecDepth 30000 in
private theorem p320 : Good weight ⟨83,11,162567942,623247725⟩ := move_good p314 83

set_option maxRecDepth 30000 in
private theorem p321 : Good weight ⟨83,12,162270599,767027513⟩ := move_good p315 83

set_option maxRecDepth 30000 in
private theorem p322 : Good weight ⟨83,13,162138199,897920730⟩ := move_good p316 83

set_option maxRecDepth 30000 in
private theorem p323 : Good weight ⟨83,9,4125174,322024771⟩ := join_good p313 p318

set_option maxRecDepth 30000 in
private theorem p324 : Good weight ⟨83,10,2094317,476780537⟩ := join_good p314 p319

set_option maxRecDepth 30000 in
private theorem p325 : Good weight ⟨83,11,1796974,623247725⟩ := join_good p315 p320

set_option maxRecDepth 30000 in
private theorem p326 : Good weight ⟨83,12,1664574,767027513⟩ := join_good p316 p321

set_option maxRecDepth 30000 in
private theorem p327 : Good weight ⟨83,13,1625470,897920730⟩ := join_good p317 p322

set_option maxRecDepth 30000 in
private theorem p328 : Good weight ⟨84,9,185322240,330896826⟩ := move_good p173 84

set_option maxRecDepth 30000 in
private theorem p329 : Good weight ⟨84,10,173470854,491370451⟩ := move_good p323 84

set_option maxRecDepth 30000 in
private theorem p330 : Good weight ⟨84,11,171439997,646126217⟩ := move_good p324 84

set_option maxRecDepth 30000 in
private theorem p331 : Good weight ⟨84,12,171142654,792593405⟩ := move_good p325 84

set_option maxRecDepth 30000 in
private theorem p332 : Good weight ⟨84,13,171010254,936373193⟩ := move_good p326 84

set_option maxRecDepth 30000 in
private theorem p333 : Good weight ⟨84,9,4125174,330896826⟩ := join_good p323 p328

set_option maxRecDepth 30000 in
private theorem p334 : Good weight ⟨84,10,2094317,491370451⟩ := join_good p324 p329

set_option maxRecDepth 30000 in
private theorem p335 : Good weight ⟨84,11,1796974,646126217⟩ := join_good p325 p330

set_option maxRecDepth 30000 in
private theorem p336 : Good weight ⟨84,12,1664574,792593405⟩ := join_good p326 p331

set_option maxRecDepth 30000 in
private theorem p337 : Good weight ⟨84,13,1625470,936373193⟩ := join_good p327 p332

set_option maxRecDepth 30000 in
private theorem p338 : Good weight ⟨85,9,197717830,343292416⟩ := move_good p173 85

set_option maxRecDepth 30000 in
private theorem p339 : Good weight ⟨85,10,185866444,512638096⟩ := move_good p333 85

set_option maxRecDepth 30000 in
private theorem p340 : Good weight ⟨85,11,183835587,673111721⟩ := move_good p334 85

set_option maxRecDepth 30000 in
private theorem p341 : Good weight ⟨85,12,183538244,827867487⟩ := move_good p335 85

set_option maxRecDepth 30000 in
private theorem p342 : Good weight ⟨85,13,183405844,974334675⟩ := move_good p336 85

set_option maxRecDepth 30000 in
private theorem p343 : Good weight ⟨85,9,4125174,343292416⟩ := join_good p333 p338

set_option maxRecDepth 30000 in
private theorem p344 : Good weight ⟨85,10,2094317,512638096⟩ := join_good p334 p339

set_option maxRecDepth 30000 in
private theorem p345 : Good weight ⟨85,11,1796974,673111721⟩ := join_good p335 p340

set_option maxRecDepth 30000 in
private theorem p346 : Good weight ⟨85,12,1664574,827867487⟩ := join_good p336 p341

set_option maxRecDepth 30000 in
private theorem p347 : Good weight ⟨85,13,1625470,974334675⟩ := join_good p337 p342

set_option maxRecDepth 30000 in
private theorem p348 : Good weight ⟨86,9,204164791,349739377⟩ := move_good p173 86

set_option maxRecDepth 30000 in
private theorem p349 : Good weight ⟨86,10,192313405,531480647⟩ := move_good p343 86

set_option maxRecDepth 30000 in
private theorem p350 : Good weight ⟨86,11,190282548,700826327⟩ := move_good p344 86

set_option maxRecDepth 30000 in
private theorem p351 : Good weight ⟨86,12,189985205,861299952⟩ := move_good p345 86

set_option maxRecDepth 30000 in
private theorem p352 : Good weight ⟨86,13,189852805,1016055718⟩ := move_good p346 86

set_option maxRecDepth 30000 in
private theorem p353 : Good weight ⟨86,9,4125174,349739377⟩ := join_good p343 p348

set_option maxRecDepth 30000 in
private theorem p354 : Good weight ⟨86,10,2094317,531480647⟩ := join_good p344 p349

set_option maxRecDepth 30000 in
private theorem p355 : Good weight ⟨86,11,1796974,700826327⟩ := join_good p345 p350

set_option maxRecDepth 30000 in
private theorem p356 : Good weight ⟨86,12,1664574,861299952⟩ := join_good p346 p351

set_option maxRecDepth 30000 in
private theorem p357 : Good weight ⟨86,13,1625470,1016055718⟩ := join_good p347 p352

set_option maxRecDepth 30000 in
private theorem p358 : Good weight ⟨87,9,207451844,353026430⟩ := move_good p173 87

set_option maxRecDepth 30000 in
private theorem p359 : Good weight ⟨87,10,195600458,541214661⟩ := move_good p353 87

set_option maxRecDepth 30000 in
private theorem p360 : Good weight ⟨87,11,193569601,722955931⟩ := move_good p354 87

set_option maxRecDepth 30000 in
private theorem p361 : Good weight ⟨87,12,193272258,892301611⟩ := move_good p355 87

set_option maxRecDepth 30000 in
private theorem p362 : Good weight ⟨87,13,193139858,1052775236⟩ := move_good p356 87

set_option maxRecDepth 30000 in
private theorem p363 : Good weight ⟨87,9,4125174,353026430⟩ := join_good p353 p358

set_option maxRecDepth 30000 in
private theorem p364 : Good weight ⟨87,10,2094317,541214661⟩ := join_good p354 p359

set_option maxRecDepth 30000 in
private theorem p365 : Good weight ⟨87,11,1796974,722955931⟩ := join_good p355 p360

set_option maxRecDepth 30000 in
private theorem p366 : Good weight ⟨87,12,1664574,892301611⟩ := join_good p356 p361

set_option maxRecDepth 30000 in
private theorem p367 : Good weight ⟨87,13,1625470,1052775236⟩ := join_good p357 p362

set_option maxRecDepth 30000 in
private theorem p368 : Good weight ⟨88,9,214154943,359729529⟩ := move_good p173 88

set_option maxRecDepth 30000 in
private theorem p369 : Good weight ⟨88,10,202303557,551204813⟩ := move_good p363 88

set_option maxRecDepth 30000 in
private theorem p370 : Good weight ⟨88,11,200272700,739393044⟩ := move_good p364 88

set_option maxRecDepth 30000 in
private theorem p371 : Good weight ⟨88,12,199975357,921134314⟩ := move_good p365 88

set_option maxRecDepth 30000 in
private theorem p372 : Good weight ⟨88,13,199842957,1090479994⟩ := move_good p366 88

set_option maxRecDepth 30000 in
private theorem p373 : Good weight ⟨88,9,4125174,359729529⟩ := join_good p363 p368

set_option maxRecDepth 30000 in
private theorem p374 : Good weight ⟨88,10,2094317,551204813⟩ := join_good p364 p369

set_option maxRecDepth 30000 in
private theorem p375 : Good weight ⟨88,11,1796974,739393044⟩ := join_good p365 p370

set_option maxRecDepth 30000 in
private theorem p376 : Good weight ⟨88,12,1664574,921134314⟩ := join_good p366 p371

set_option maxRecDepth 30000 in
private theorem p377 : Good weight ⟨88,13,1625470,1090479994⟩ := join_good p367 p372

set_option maxRecDepth 30000 in
private theorem p378 : Good weight ⟨89,9,235323112,380897698⟩ := move_good p173 89

set_option maxRecDepth 30000 in
private theorem p379 : Good weight ⟨89,10,223471726,579076081⟩ := move_good p373 89

set_option maxRecDepth 30000 in
private theorem p380 : Good weight ⟨89,11,221440869,770551365⟩ := move_good p374 89

set_option maxRecDepth 30000 in
private theorem p381 : Good weight ⟨89,12,221143526,958739596⟩ := move_good p375 89

set_option maxRecDepth 30000 in
private theorem p382 : Good weight ⟨89,13,221011126,1140480866⟩ := move_good p376 89

set_option maxRecDepth 30000 in
private theorem p383 : Good weight ⟨89,9,4125174,380897698⟩ := join_good p373 p378

set_option maxRecDepth 30000 in
private theorem p384 : Good weight ⟨89,10,2094317,579076081⟩ := join_good p374 p379

set_option maxRecDepth 30000 in
private theorem p385 : Good weight ⟨89,11,1796974,770551365⟩ := join_good p375 p380

set_option maxRecDepth 30000 in
private theorem p386 : Good weight ⟨89,12,1664574,958739596⟩ := join_good p376 p381

set_option maxRecDepth 30000 in
private theorem p387 : Good weight ⟨89,13,1625470,1140480866⟩ := join_good p377 p382

set_option maxRecDepth 30000 in
private theorem p388 : Good weight ⟨90,9,250347954,395922540⟩ := move_good p173 90

set_option maxRecDepth 30000 in
private theorem p389 : Good weight ⟨90,10,238496568,615269092⟩ := move_good p383 90

set_option maxRecDepth 30000 in
private theorem p390 : Good weight ⟨90,11,236465711,813447475⟩ := move_good p384 90

set_option maxRecDepth 30000 in
private theorem p391 : Good weight ⟨90,12,236168368,1004922759⟩ := move_good p385 90

set_option maxRecDepth 30000 in
private theorem p392 : Good weight ⟨90,13,236035968,1193110990⟩ := move_good p386 90

set_option maxRecDepth 30000 in
private theorem p393 : Good weight ⟨90,9,4125174,395922540⟩ := join_good p383 p388

set_option maxRecDepth 30000 in
private theorem p394 : Good weight ⟨90,10,2094317,615269092⟩ := join_good p384 p389

set_option maxRecDepth 30000 in
private theorem p395 : Good weight ⟨90,11,1796974,813447475⟩ := join_good p385 p390

set_option maxRecDepth 30000 in
private theorem p396 : Good weight ⟨90,12,1664574,1004922759⟩ := join_good p386 p391

set_option maxRecDepth 30000 in
private theorem p397 : Good weight ⟨90,13,1625470,1193110990⟩ := join_good p387 p392

set_option maxRecDepth 30000 in
private theorem p398 : Good weight ⟨91,9,258143429,403718015⟩ := move_good p173 91

set_option maxRecDepth 30000 in
private theorem p399 : Good weight ⟨91,10,246292043,638089409⟩ := move_good p393 91

set_option maxRecDepth 30000 in
private theorem p400 : Good weight ⟨91,11,244261186,857435961⟩ := move_good p394 91

set_option maxRecDepth 30000 in
private theorem p401 : Good weight ⟨91,12,243963843,1055614344⟩ := move_good p395 91

set_option maxRecDepth 30000 in
private theorem p402 : Good weight ⟨91,13,243831443,1247089628⟩ := move_good p396 91

set_option maxRecDepth 30000 in
private theorem p403 : Good weight ⟨91,9,4125174,403718015⟩ := join_good p393 p398

set_option maxRecDepth 30000 in
private theorem p404 : Good weight ⟨91,10,2094317,638089409⟩ := join_good p394 p399

set_option maxRecDepth 30000 in
private theorem p405 : Good weight ⟨91,11,1796974,857435961⟩ := join_good p395 p400

set_option maxRecDepth 30000 in
private theorem p406 : Good weight ⟨91,12,1664574,1055614344⟩ := join_good p396 p401

set_option maxRecDepth 30000 in
private theorem p407 : Good weight ⟨91,13,1625470,1247089628⟩ := join_good p397 p402

set_option maxRecDepth 30000 in
private theorem p408 : Good weight ⟨92,9,274316135,419890721⟩ := move_good p173 92

set_option maxRecDepth 30000 in
private theorem p409 : Good weight ⟨92,10,262464749,662057590⟩ := move_good p403 92

set_option maxRecDepth 30000 in
private theorem p410 : Good weight ⟨92,11,260433892,896428984⟩ := move_good p404 92

set_option maxRecDepth 30000 in
private theorem p411 : Good weight ⟨92,12,260136549,1115775536⟩ := move_good p405 92

set_option maxRecDepth 30000 in
private theorem p412 : Good weight ⟨92,13,260004149,1313953919⟩ := move_good p406 92

set_option maxRecDepth 30000 in
private theorem p413 : Good weight ⟨92,9,4125174,419890721⟩ := join_good p403 p408

set_option maxRecDepth 30000 in
private theorem p414 : Good weight ⟨92,10,2094317,662057590⟩ := join_good p404 p409

set_option maxRecDepth 30000 in
private theorem p415 : Good weight ⟨92,11,1796974,896428984⟩ := join_good p405 p410

set_option maxRecDepth 30000 in
private theorem p416 : Good weight ⟨92,12,1664574,1115775536⟩ := join_good p406 p411

set_option maxRecDepth 30000 in
private theorem p417 : Good weight ⟨92,13,1625470,1313953919⟩ := join_good p407 p412

set_option maxRecDepth 30000 in
private theorem p418 : Good weight ⟨93,9,282699702,428274288⟩ := move_good p173 93

set_option maxRecDepth 30000 in
private theorem p419 : Good weight ⟨93,10,270848316,686613863⟩ := move_good p413 93

set_option maxRecDepth 30000 in
private theorem p420 : Good weight ⟨93,11,268817459,928780732⟩ := move_good p414 93

set_option maxRecDepth 30000 in
private theorem p421 : Good weight ⟨93,12,268520116,1163152126⟩ := move_good p415 93

set_option maxRecDepth 30000 in
private theorem p422 : Good weight ⟨93,13,268387716,1382498678⟩ := move_good p416 93

set_option maxRecDepth 30000 in
private theorem p423 : Good weight ⟨93,9,4125174,428274288⟩ := join_good p413 p418

set_option maxRecDepth 30000 in
private theorem p424 : Good weight ⟨93,10,2094317,686613863⟩ := join_good p414 p419

set_option maxRecDepth 30000 in
private theorem p425 : Good weight ⟨93,11,1796974,928780732⟩ := join_good p415 p420

set_option maxRecDepth 30000 in
private theorem p426 : Good weight ⟨93,12,1664574,1163152126⟩ := join_good p416 p421

set_option maxRecDepth 30000 in
private theorem p427 : Good weight ⟨93,13,1625470,1382498678⟩ := join_good p417 p422

set_option maxRecDepth 30000 in
private theorem p428 : Good weight ⟨94,9,295655579,441230165⟩ := move_good p173 94

set_option maxRecDepth 30000 in
private theorem p429 : Good weight ⟨94,10,283804193,707953307⟩ := move_good p423 94

set_option maxRecDepth 30000 in
private theorem p430 : Good weight ⟨94,11,281773336,966292882⟩ := move_good p424 94

set_option maxRecDepth 30000 in
private theorem p431 : Good weight ⟨94,12,281475993,1208459751⟩ := move_good p425 94

set_option maxRecDepth 30000 in
private theorem p432 : Good weight ⟨94,13,281343593,1442831145⟩ := move_good p426 94

set_option maxRecDepth 30000 in
private theorem p433 : Good weight ⟨94,9,4125174,441230165⟩ := join_good p423 p428

set_option maxRecDepth 30000 in
private theorem p434 : Good weight ⟨94,10,2094317,707953307⟩ := join_good p424 p429

set_option maxRecDepth 30000 in
private theorem p435 : Good weight ⟨94,11,1796974,966292882⟩ := join_good p425 p430

set_option maxRecDepth 30000 in
private theorem p436 : Good weight ⟨94,12,1664574,1208459751⟩ := join_good p426 p431

set_option maxRecDepth 30000 in
private theorem p437 : Good weight ⟨94,13,1625470,1442831145⟩ := join_good p427 p432

set_option maxRecDepth 30000 in
private theorem p438 : Good weight ⟨95,9,322977462,468552048⟩ := move_good p173 95

set_option maxRecDepth 30000 in
private theorem p439 : Good weight ⟨95,10,311126076,748231067⟩ := move_good p433 95

set_option maxRecDepth 30000 in
private theorem p440 : Good weight ⟨95,11,309095219,1014954209⟩ := move_good p434 95

set_option maxRecDepth 30000 in
private theorem p441 : Good weight ⟨95,12,308797876,1273293784⟩ := move_good p435 95

set_option maxRecDepth 30000 in
private theorem p442 : Good weight ⟨95,9,4125174,468552048⟩ := join_good p433 p438

set_option maxRecDepth 30000 in
private theorem p443 : Good weight ⟨95,10,2094317,748231067⟩ := join_good p434 p439

set_option maxRecDepth 30000 in
private theorem p444 : Good weight ⟨95,11,1796974,1014954209⟩ := join_good p435 p440

set_option maxRecDepth 30000 in
private theorem p445 : Good weight ⟨95,12,1664574,1273293784⟩ := join_good p436 p441

set_option maxRecDepth 30000 in
private theorem p446 : Good weight ⟨96,9,327718701,473293287⟩ := move_good p173 96

set_option maxRecDepth 30000 in
private theorem p447 : Good weight ⟨96,10,315867315,780294189⟩ := move_good p442 96

set_option maxRecDepth 30000 in
private theorem p448 : Good weight ⟨96,11,313836458,1059973208⟩ := move_good p443 96

set_option maxRecDepth 30000 in
private theorem p449 : Good weight ⟨96,12,313539115,1326696350⟩ := move_good p444 96

set_option maxRecDepth 30000 in
private theorem p450 : Good weight ⟨96,9,4125174,473293287⟩ := join_good p442 p446

set_option maxRecDepth 30000 in
private theorem p451 : Good weight ⟨96,10,2094317,780294189⟩ := join_good p443 p447

set_option maxRecDepth 30000 in
private theorem p452 : Good weight ⟨96,11,1796974,1059973208⟩ := join_good p444 p448

set_option maxRecDepth 30000 in
private theorem p453 : Good weight ⟨96,12,1664574,1326696350⟩ := join_good p445 p449

set_option maxRecDepth 30000 in
private theorem p454 : Good weight ⟨97,9,372902259,518476845⟩ := move_good p173 97

set_option maxRecDepth 30000 in
private theorem p455 : Good weight ⟨97,10,361050873,830218986⟩ := move_good p450 97

set_option maxRecDepth 30000 in
private theorem p456 : Good weight ⟨97,11,359020016,1137219888⟩ := move_good p451 97

set_option maxRecDepth 30000 in
private theorem p457 : Good weight ⟨97,12,358722673,1416898907⟩ := move_good p452 97

set_option maxRecDepth 30000 in
private theorem p458 : Good weight ⟨97,9,4125174,518476845⟩ := join_good p450 p454

set_option maxRecDepth 30000 in
private theorem p459 : Good weight ⟨97,10,2094317,830218986⟩ := join_good p451 p455

set_option maxRecDepth 30000 in
private theorem p460 : Good weight ⟨97,11,1796974,1137219888⟩ := join_good p452 p456

set_option maxRecDepth 30000 in
private theorem p461 : Good weight ⟨97,12,1664574,1416898907⟩ := join_good p453 p457

set_option maxRecDepth 30000 in
private theorem p462 : Good weight ⟨98,9,389001667,534576253⟩ := move_good p173 98

set_option maxRecDepth 30000 in
private theorem p463 : Good weight ⟨98,10,377150281,891501952⟩ := move_good p458 98

set_option maxRecDepth 30000 in
private theorem p464 : Good weight ⟨98,11,375119424,1203244093⟩ := move_good p459 98

set_option maxRecDepth 30000 in
private theorem p465 : Good weight ⟨98,12,374822081,1510244995⟩ := move_good p460 98

set_option maxRecDepth 30000 in
private theorem p466 : Good weight ⟨98,9,4125174,534576253⟩ := join_good p458 p462

set_option maxRecDepth 30000 in
private theorem p467 : Good weight ⟨98,10,2094317,891501952⟩ := join_good p459 p463

set_option maxRecDepth 30000 in
private theorem p468 : Good weight ⟨98,11,1796974,1203244093⟩ := join_good p460 p464

set_option maxRecDepth 30000 in
private theorem p469 : Good weight ⟨98,12,1664574,1510244995⟩ := join_good p461 p465

set_option maxRecDepth 30000 in
private theorem p470 : Good weight ⟨99,9,417036735,562611321⟩ := move_good p173 99

set_option maxRecDepth 30000 in
private theorem p471 : Good weight ⟨99,10,405185349,935636428⟩ := move_good p466 99

set_option maxRecDepth 30000 in
private theorem p472 : Good weight ⟨99,11,403154492,1292562127⟩ := move_good p467 99

set_option maxRecDepth 30000 in
private theorem p473 : Good weight ⟨99,9,4125174,562611321⟩ := join_good p466 p470

set_option maxRecDepth 30000 in
private theorem p474 : Good weight ⟨99,10,2094317,935636428⟩ := join_good p467 p471

set_option maxRecDepth 30000 in
private theorem p475 : Good weight ⟨99,11,1796974,1292562127⟩ := join_good p468 p472

set_option maxRecDepth 30000 in
private theorem p476 : Good weight ⟨100,9,434598839,580173425⟩ := move_good p173 100

set_option maxRecDepth 30000 in
private theorem p477 : Good weight ⟨100,10,422747453,981233600⟩ := move_good p473 100

set_option maxRecDepth 30000 in
private theorem p478 : Good weight ⟨100,11,420716596,1354258707⟩ := move_good p474 100

set_option maxRecDepth 30000 in
private theorem p479 : Good weight ⟨100,9,4125174,580173425⟩ := join_good p473 p476

set_option maxRecDepth 30000 in
private theorem p480 : Good weight ⟨100,10,2094317,981233600⟩ := join_good p474 p477

set_option maxRecDepth 30000 in
private theorem p481 : Good weight ⟨100,11,1796974,1354258707⟩ := join_good p475 p478

set_option maxRecDepth 30000 in
private theorem p482 : Good weight ⟨101,9,452731498,598306084⟩ := move_good p173 101

set_option maxRecDepth 30000 in
private theorem p483 : Good weight ⟨101,10,440880112,1016928363⟩ := move_good p479 101

set_option maxRecDepth 30000 in
private theorem p484 : Good weight ⟨101,11,438849255,1417988538⟩ := move_good p480 101

set_option maxRecDepth 30000 in
private theorem p485 : Good weight ⟨101,9,4125174,598306084⟩ := join_good p479 p482

set_option maxRecDepth 30000 in
private theorem p486 : Good weight ⟨101,10,2094317,1016928363⟩ := join_good p480 p483

set_option maxRecDepth 30000 in
private theorem p487 : Good weight ⟨101,11,1796974,1417988538⟩ := join_good p481 p484

set_option maxRecDepth 30000 in
private theorem p488 : Good weight ⟨102,9,458904617,604479203⟩ := move_good p173 102

set_option maxRecDepth 30000 in
private theorem p489 : Good weight ⟨102,10,447053231,1041234141⟩ := move_good p485 102

set_option maxRecDepth 30000 in
private theorem p490 : Good weight ⟨102,9,4125174,604479203⟩ := join_good p485 p488

set_option maxRecDepth 30000 in
private theorem p491 : Good weight ⟨102,10,2094317,1041234141⟩ := join_good p486 p489

set_option maxRecDepth 30000 in
private theorem p492 : Good weight ⟨103,9,477817056,623391642⟩ := move_good p173 103

set_option maxRecDepth 30000 in
private theorem p493 : Good weight ⟨103,10,465965670,1066319699⟩ := move_good p490 103

set_option maxRecDepth 30000 in
private theorem p494 : Good weight ⟨103,9,4125174,623391642⟩ := join_good p490 p492

set_option maxRecDepth 30000 in
private theorem p495 : Good weight ⟨103,10,2094317,1066319699⟩ := join_good p491 p493

set_option maxRecDepth 30000 in
private theorem p496 : Good weight ⟨104,9,510675709,656250295⟩ := move_good p173 104

set_option maxRecDepth 30000 in
private theorem p497 : Good weight ⟨104,10,498824323,1118090791⟩ := move_good p494 104

set_option maxRecDepth 30000 in
private theorem p498 : Good weight ⟨104,9,4125174,656250295⟩ := join_good p494 p496

set_option maxRecDepth 30000 in
private theorem p499 : Good weight ⟨104,10,2094317,1118090791⟩ := join_good p495 p497

set_option maxRecDepth 30000 in
private theorem p500 : Good weight ⟨105,9,531214140,676788726⟩ := move_good p173 105

set_option maxRecDepth 30000 in
private theorem p501 : Good weight ⟨105,10,519362754,1171487875⟩ := move_good p498 105

set_option maxRecDepth 30000 in
private theorem p502 : Good weight ⟨105,9,4125174,676788726⟩ := join_good p498 p500

set_option maxRecDepth 30000 in
private theorem p503 : Good weight ⟨105,10,2094317,1171487875⟩ := join_good p499 p501

set_option maxRecDepth 30000 in
private theorem p504 : Good weight ⟨106,9,552385550,697960136⟩ := move_good p173 106

set_option maxRecDepth 30000 in
private theorem p505 : Good weight ⟨106,10,540534164,1213197716⟩ := move_good p502 106

set_option maxRecDepth 30000 in
private theorem p506 : Good weight ⟨106,9,4125174,697960136⟩ := join_good p502 p504

set_option maxRecDepth 30000 in
private theorem p507 : Good weight ⟨106,10,2094317,1213197716⟩ := join_good p503 p505

set_option maxRecDepth 30000 in
private theorem p508 : Good weight ⟨107,9,559585570,705160156⟩ := move_good p173 107

set_option maxRecDepth 30000 in
private theorem p509 : Good weight ⟨107,10,547734184,1241569146⟩ := move_good p506 107

set_option maxRecDepth 30000 in
private theorem p510 : Good weight ⟨107,9,4125174,705160156⟩ := join_good p506 p508

set_option maxRecDepth 30000 in
private theorem p511 : Good weight ⟨107,10,2094317,1241569146⟩ := join_good p507 p509

set_option maxRecDepth 30000 in
private theorem p512 : Good weight ⟨108,9,581621000,727195586⟩ := move_good p173 108

set_option maxRecDepth 30000 in
private theorem p513 : Good weight ⟨108,10,569769614,1270804596⟩ := move_good p510 108

set_option maxRecDepth 30000 in
private theorem p514 : Good weight ⟨108,9,4125174,727195586⟩ := join_good p510 p512

set_option maxRecDepth 30000 in
private theorem p515 : Good weight ⟨108,10,2094317,1270804596⟩ := join_good p511 p513

set_option maxRecDepth 30000 in
private theorem p516 : Good weight ⟨109,9,604319649,749894235⟩ := move_good p173 109

set_option maxRecDepth 30000 in
private theorem p517 : Good weight ⟨109,10,592468263,1315538675⟩ := move_good p514 109

set_option maxRecDepth 30000 in
private theorem p518 : Good weight ⟨109,9,4125174,749894235⟩ := join_good p514 p516

set_option maxRecDepth 30000 in
private theorem p519 : Good weight ⟨109,10,2094317,1315538675⟩ := join_good p515 p517

set_option maxRecDepth 30000 in
private theorem p520 : Good weight ⟨110,9,619827038,765401624⟩ := move_good p173 110

set_option maxRecDepth 30000 in
private theorem p521 : Good weight ⟨110,10,607975652,1353744713⟩ := move_good p518 110

set_option maxRecDepth 30000 in
private theorem p522 : Good weight ⟨110,9,4125174,765401624⟩ := join_good p518 p520

set_option maxRecDepth 30000 in
private theorem p523 : Good weight ⟨110,10,2094317,1353744713⟩ := join_good p519 p521

set_option maxRecDepth 30000 in
private theorem p524 : Good weight ⟨111,9,627694693,773269279⟩ := move_good p173 111

set_option maxRecDepth 30000 in
private theorem p525 : Good weight ⟨111,10,615843307,1377119757⟩ := move_good p522 111

set_option maxRecDepth 30000 in
private theorem p526 : Good weight ⟨111,9,4125174,773269279⟩ := join_good p522 p524

set_option maxRecDepth 30000 in
private theorem p527 : Good weight ⟨111,10,2094317,1377119757⟩ := join_good p523 p525

set_option maxRecDepth 30000 in
private theorem p528 : Good weight ⟨112,9,676527318,822101904⟩ := move_good p173 112

set_option maxRecDepth 30000 in
private theorem p529 : Good weight ⟨112,10,664675932,1433820037⟩ := move_good p526 112

set_option maxRecDepth 30000 in
private theorem p530 : Good weight ⟨112,9,4125174,822101904⟩ := join_good p526 p528

set_option maxRecDepth 30000 in
private theorem p531 : Good weight ⟨112,10,2094317,1433820037⟩ := join_good p527 p529

set_option maxRecDepth 30000 in
private theorem p532 : Good weight ⟨113,9,719406544,864981130⟩ := move_good p173 113

set_option maxRecDepth 30000 in
private theorem p533 : Good weight ⟨113,9,4125174,864981130⟩ := join_good p530 p532

set_option maxRecDepth 30000 in
private theorem p534 : Good weight ⟨114,9,728226875,873801461⟩ := move_good p173 114

set_option maxRecDepth 30000 in
private theorem p535 : Good weight ⟨114,9,4125174,873801461⟩ := join_good p533 p534

set_option maxRecDepth 30000 in
private theorem p536 : Good weight ⟨115,9,746116122,891690708⟩ := move_good p173 115

set_option maxRecDepth 30000 in
private theorem p537 : Good weight ⟨115,9,4125174,891690708⟩ := join_good p535 p536

set_option maxRecDepth 30000 in
private theorem p538 : Good weight ⟨116,9,773579207,919153793⟩ := move_good p173 116

set_option maxRecDepth 30000 in
private theorem p539 : Good weight ⟨116,9,4125174,919153793⟩ := join_good p537 p538

set_option maxRecDepth 30000 in
private theorem p540 : Good weight ⟨117,9,801809839,947384425⟩ := move_good p173 117

set_option maxRecDepth 30000 in
private theorem p541 : Good weight ⟨117,9,4125174,947384425⟩ := join_good p539 p540

set_option maxRecDepth 30000 in
private theorem p542 : Good weight ⟨118,9,811393061,956967647⟩ := move_good p173 118

set_option maxRecDepth 30000 in
private theorem p543 : Good weight ⟨118,9,4125174,956967647⟩ := join_good p541 p542

set_option maxRecDepth 30000 in
private theorem p544 : Good weight ⟨119,9,870746056,1016320642⟩ := move_good p173 119

set_option maxRecDepth 30000 in
private theorem p545 : Good weight ⟨119,9,4125174,1016320642⟩ := join_good p543 p544

set_option maxRecDepth 30000 in
private theorem p546 : Good weight ⟨120,9,891249361,1036823947⟩ := move_good p173 120

set_option maxRecDepth 30000 in
private theorem p547 : Good weight ⟨120,9,4125174,1036823947⟩ := join_good p545 p546

set_option maxRecDepth 30000 in
private theorem p548 : Good weight ⟨121,9,922693173,1068267759⟩ := move_good p173 121

set_option maxRecDepth 30000 in
private theorem p549 : Good weight ⟨121,9,4125174,1068267759⟩ := join_good p547 p548

set_option maxRecDepth 30000 in
private theorem p550 : Good weight ⟨122,9,965926999,1111501585⟩ := move_good p173 122

set_option maxRecDepth 30000 in
private theorem p551 : Good weight ⟨122,9,4125174,1111501585⟩ := join_good p549 p550

set_option maxRecDepth 30000 in
private theorem p552 : Good weight ⟨123,9,1022122155,1167696741⟩ := move_good p173 123

set_option maxRecDepth 30000 in
private theorem p553 : Good weight ⟨123,9,4125174,1167696741⟩ := join_good p551 p552

set_option maxRecDepth 30000 in
private theorem p554 : Good weight ⟨124,9,1068844009,1214418595⟩ := move_good p173 124

set_option maxRecDepth 30000 in
private theorem p555 : Good weight ⟨124,9,4125174,1214418595⟩ := join_good p553 p554

set_option maxRecDepth 30000 in
private theorem p556 : Good weight ⟨125,9,1129512708,1275087294⟩ := move_good p173 125

set_option maxRecDepth 30000 in
private theorem p557 : Good weight ⟨125,9,4125174,1275087294⟩ := join_good p555 p556

set_option maxRecDepth 30000 in
private theorem p558 : Good weight ⟨126,9,1179905326,1325479912⟩ := move_good p173 126

set_option maxRecDepth 30000 in
private theorem p559 : Good weight ⟨126,9,4125174,1325479912⟩ := join_good p557 p558

set_option maxRecDepth 30000 in
private theorem p560 : Good weight ⟨127,9,1218807683,1364382269⟩ := move_good p173 127

set_option maxRecDepth 30000 in
private theorem p561 : Good weight ⟨127,9,4125174,1364382269⟩ := join_good p559 p560

set_option maxRecDepth 30000 in
private theorem p562 : Good weight ⟨128,9,1258677171,1404251757⟩ := move_good p173 128

set_option maxRecDepth 30000 in
private theorem p563 : Good weight ⟨128,9,4125174,1404251757⟩ := join_good p561 p562

set_option maxRecDepth 30000 in
private theorem p564 : Good weight ⟨129,9,1285801970,1431376556⟩ := move_good p173 129

set_option maxRecDepth 30000 in
private theorem p565 : Good weight ⟨129,9,4125174,1431376556⟩ := join_good p563 p564

private theorem primeSums {n k q : ℕ} (hn : n≤140) (found : Reach weight (range n) k q) :
    ∃ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ 7≤p) ∧ t.card=k ∧ (∑ p ∈ t,p^4)=240*q+k := by
  obtain ⟨s,sub,card,sm⟩ := found
  have lim (i : ℕ) (hi : i ∈ s) : i < 140 := (Finset.mem_range.mp (sub hi)).trans_le hn
  have inj : Set.InjOn atPrime (↑s : Set ℕ) := fun i hi j hj eq =>
    FourthQuotientCount.DAG.Audit.CompactRoutes.unique_primes i (lim i hi) j (lim j hj) eq
  refine ⟨s.image atPrime,?_,(Finset.card_image_of_injOn inj).trans card,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    have truth := FourthQuotientCount.DAG.Audit.CompactRoutes.primes_ok i (lim i hi)
    exact ⟨truth.1,truth.2.1⟩
  · rw [Finset.sum_image (fun i hi j hj same => inj hi hj same)]
    calc
      _ = ∑ i ∈ s, (240*weight i+1) := Finset.sum_congr rfl (fun i hi =>
        (FourthQuotientCount.DAG.Audit.CompactRoutes.primes_ok i (lim i hi)).2.2.2)
      _ = _ := by rw [Finset.sum_add_distrib, ←Finset.mul_sum, sm]; simp [card]


set_option maxRecDepth 30000 in
theorem coverage : OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro k q first last lower upper
  interval_cases k
  · exact primeSums (n:=129) (by decide) (p565 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=112) (by decide) (p531 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=101) (by decide) (p487 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=98) (by decide) (p469 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=94) (by decide) (p437 q lower (le_trans upper (by decide)))
end NoeMiddleCardinality

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H1_R1.H1 := NoeMiddleCardinality.coverage
