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
  (1467814,[1467815,2694898,3778834,4458198,5046357,5592522,6061484,6495069,6863941,7125367,7323110,4648884,5189446,5739715,5977394],[(11,1796974,3854249),(12,1664574,4648883),(13,1625470,5189445),(14,1737921,5739714),(15,2020438,5977393)])]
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
theorem stage30 : StageGood 30 := stage_from ok30 one30 (by decide +kernel) (by decide +kernel) (by decide +kernel)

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
private theorem p1 : Good weight ⟨30,19,4143582,6200857⟩ := by
  have eq : flip weight ⟨30,11,1796974,3854249⟩ = ⟨30,19,4143582,6200857⟩ := by decide +kernel
  exact eq ▸ flip_good p0

set_option maxRecDepth 30000 in
private theorem p2 : Good weight ⟨30,12,1664574,4648883⟩ := FourthSuffixBank.Cert.stage30 (12,1664574,4648883) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p3 : Good weight ⟨30,18,3348948,6333257⟩ := by
  have eq : flip weight ⟨30,12,1664574,4648883⟩ = ⟨30,18,3348948,6333257⟩ := by decide +kernel
  exact eq ▸ flip_good p2

set_option maxRecDepth 30000 in
private theorem p4 : Good weight ⟨30,13,1625470,5189445⟩ := FourthSuffixBank.Cert.stage30 (13,1625470,5189445) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p5 : Good weight ⟨30,17,2808386,6372361⟩ := by
  have eq : flip weight ⟨30,13,1625470,5189445⟩ = ⟨30,17,2808386,6372361⟩ := by decide +kernel
  exact eq ▸ flip_good p4

set_option maxRecDepth 30000 in
private theorem p6 : Good weight ⟨30,14,1737921,5739714⟩ := FourthSuffixBank.Cert.stage30 (14,1737921,5739714) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p7 : Good weight ⟨30,16,2258117,6259910⟩ := by
  have eq : flip weight ⟨30,14,1737921,5739714⟩ = ⟨30,16,2258117,6259910⟩ := by decide +kernel
  exact eq ▸ flip_good p6

set_option maxRecDepth 30000 in
private theorem p8 : Good weight ⟨30,15,2020438,5977393⟩ := FourthSuffixBank.Cert.stage30 (15,2020438,5977393) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p9 : Good weight ⟨31,12,3352395,5409670⟩ := move_good p0 31

set_option maxRecDepth 30000 in
private theorem p10 : Good weight ⟨31,13,3219995,6204304⟩ := move_good p2 31

set_option maxRecDepth 30000 in
private theorem p11 : Good weight ⟨31,14,3180891,6744866⟩ := move_good p4 31

set_option maxRecDepth 30000 in
private theorem p12 : Good weight ⟨31,15,3293342,7295135⟩ := move_good p6 31

set_option maxRecDepth 30000 in
private theorem p13 : Good weight ⟨31,16,3575859,7532814⟩ := move_good p8 31

set_option maxRecDepth 30000 in
private theorem p14 : Good weight ⟨31,17,3813538,7815331⟩ := move_good p7 31

set_option maxRecDepth 30000 in
private theorem p15 : Good weight ⟨31,18,4363807,7927782⟩ := move_good p5 31

set_option maxRecDepth 30000 in
private theorem p16 : Good weight ⟨31,19,4904369,7888678⟩ := move_good p3 31

set_option maxRecDepth 30000 in
private theorem p17 : Good weight ⟨31,12,1664574,5409670⟩ := join_good p2 p9

set_option maxRecDepth 30000 in
private theorem p18 : Good weight ⟨31,13,1625470,6204304⟩ := join_good p4 p10

set_option maxRecDepth 30000 in
private theorem p19 : Good weight ⟨31,14,1737921,6744866⟩ := join_good p6 p11

set_option maxRecDepth 30000 in
private theorem p20 : Good weight ⟨31,15,2020438,7295135⟩ := join_good p8 p12

set_option maxRecDepth 30000 in
private theorem p21 : Good weight ⟨31,16,2258117,7532814⟩ := join_good p7 p13

set_option maxRecDepth 30000 in
private theorem p22 : Good weight ⟨31,17,2808386,7815331⟩ := join_good p5 p14

set_option maxRecDepth 30000 in
private theorem p23 : Good weight ⟨31,18,3348948,7927782⟩ := join_good p3 p15

set_option maxRecDepth 30000 in
private theorem p24 : Good weight ⟨31,19,4143582,7888678⟩ := join_good p1 p16

set_option maxRecDepth 30000 in
private theorem p25 : Good weight ⟨32,12,3850659,5907934⟩ := move_good p0 32

set_option maxRecDepth 30000 in
private theorem p26 : Good weight ⟨32,13,3718259,7463355⟩ := move_good p17 32

set_option maxRecDepth 30000 in
private theorem p27 : Good weight ⟨32,14,3679155,8257989⟩ := move_good p18 32

set_option maxRecDepth 30000 in
private theorem p28 : Good weight ⟨32,15,3791606,8798551⟩ := move_good p19 32

set_option maxRecDepth 30000 in
private theorem p29 : Good weight ⟨32,16,4074123,9348820⟩ := move_good p20 32

set_option maxRecDepth 30000 in
private theorem p30 : Good weight ⟨32,17,4311802,9586499⟩ := move_good p21 32

set_option maxRecDepth 30000 in
private theorem p31 : Good weight ⟨32,18,4862071,9869016⟩ := move_good p22 32

set_option maxRecDepth 30000 in
private theorem p32 : Good weight ⟨32,19,5402633,9981467⟩ := move_good p23 32

set_option maxRecDepth 30000 in
private theorem p33 : Good weight ⟨32,12,1664574,5907934⟩ := join_good p17 p25

set_option maxRecDepth 30000 in
private theorem p34 : Good weight ⟨32,13,1625470,7463355⟩ := join_good p18 p26

set_option maxRecDepth 30000 in
private theorem p35 : Good weight ⟨32,14,1737921,8257989⟩ := join_good p19 p27

set_option maxRecDepth 30000 in
private theorem p36 : Good weight ⟨32,15,2020438,8798551⟩ := join_good p20 p28

set_option maxRecDepth 30000 in
private theorem p37 : Good weight ⟨32,16,2258117,9348820⟩ := join_good p21 p29

set_option maxRecDepth 30000 in
private theorem p38 : Good weight ⟨32,17,2808386,9586499⟩ := join_good p22 p30

set_option maxRecDepth 30000 in
private theorem p39 : Good weight ⟨32,18,3348948,9869016⟩ := join_good p23 p31

set_option maxRecDepth 30000 in
private theorem p40 : Good weight ⟨32,19,4143582,9981467⟩ := join_good p24 p32

set_option maxRecDepth 30000 in
private theorem p41 : Good weight ⟨33,12,3963164,6020439⟩ := move_good p0 33

set_option maxRecDepth 30000 in
private theorem p42 : Good weight ⟨33,13,3830764,8074124⟩ := move_good p33 33

set_option maxRecDepth 30000 in
private theorem p43 : Good weight ⟨33,14,3791660,9629545⟩ := move_good p34 33

set_option maxRecDepth 30000 in
private theorem p44 : Good weight ⟨33,15,3904111,10424179⟩ := move_good p35 33

set_option maxRecDepth 30000 in
private theorem p45 : Good weight ⟨33,16,4186628,10964741⟩ := move_good p36 33

set_option maxRecDepth 30000 in
private theorem p46 : Good weight ⟨33,17,4424307,11515010⟩ := move_good p37 33

set_option maxRecDepth 30000 in
private theorem p47 : Good weight ⟨33,18,4974576,11752689⟩ := move_good p38 33

set_option maxRecDepth 30000 in
private theorem p48 : Good weight ⟨33,19,5515138,12035206⟩ := move_good p39 33

set_option maxRecDepth 30000 in
private theorem p49 : Good weight ⟨33,12,1664574,6020439⟩ := join_good p33 p41

set_option maxRecDepth 30000 in
private theorem p50 : Good weight ⟨33,13,1625470,8074124⟩ := join_good p34 p42

set_option maxRecDepth 30000 in
private theorem p51 : Good weight ⟨33,14,1737921,9629545⟩ := join_good p35 p43

set_option maxRecDepth 30000 in
private theorem p52 : Good weight ⟨33,15,2020438,10424179⟩ := join_good p36 p44

set_option maxRecDepth 30000 in
private theorem p53 : Good weight ⟨33,16,2258117,10964741⟩ := join_good p37 p45

set_option maxRecDepth 30000 in
private theorem p54 : Good weight ⟨33,17,2808386,11515010⟩ := join_good p38 p46

set_option maxRecDepth 30000 in
private theorem p55 : Good weight ⟨33,18,3348948,11752689⟩ := join_good p39 p47

set_option maxRecDepth 30000 in
private theorem p56 : Good weight ⟨33,19,4143582,12035206⟩ := join_good p40 p48

set_option maxRecDepth 30000 in
private theorem p57 : Good weight ⟨34,12,4328529,6385804⟩ := move_good p0 34

set_option maxRecDepth 30000 in
private theorem p58 : Good weight ⟨34,13,4196129,8551994⟩ := move_good p49 34

set_option maxRecDepth 30000 in
private theorem p59 : Good weight ⟨34,14,4157025,10605679⟩ := move_good p50 34

set_option maxRecDepth 30000 in
private theorem p60 : Good weight ⟨34,15,4269476,12161100⟩ := move_good p51 34

set_option maxRecDepth 30000 in
private theorem p61 : Good weight ⟨34,16,4551993,12955734⟩ := move_good p52 34

set_option maxRecDepth 30000 in
private theorem p62 : Good weight ⟨34,17,4789672,13496296⟩ := move_good p53 34

set_option maxRecDepth 30000 in
private theorem p63 : Good weight ⟨34,18,5339941,14046565⟩ := move_good p54 34

set_option maxRecDepth 30000 in
private theorem p64 : Good weight ⟨34,19,5880503,14284244⟩ := move_good p55 34

set_option maxRecDepth 30000 in
private theorem p65 : Good weight ⟨34,12,1664574,6385804⟩ := join_good p49 p57

set_option maxRecDepth 30000 in
private theorem p66 : Good weight ⟨34,13,1625470,8551994⟩ := join_good p50 p58

set_option maxRecDepth 30000 in
private theorem p67 : Good weight ⟨34,14,1737921,10605679⟩ := join_good p51 p59

set_option maxRecDepth 30000 in
private theorem p68 : Good weight ⟨34,15,2020438,12161100⟩ := join_good p52 p60

set_option maxRecDepth 30000 in
private theorem p69 : Good weight ⟨34,16,2258117,12955734⟩ := join_good p53 p61

set_option maxRecDepth 30000 in
private theorem p70 : Good weight ⟨34,17,2808386,13496296⟩ := join_good p54 p62

set_option maxRecDepth 30000 in
private theorem p71 : Good weight ⟨34,18,3348948,14046565⟩ := join_good p55 p63

set_option maxRecDepth 30000 in
private theorem p72 : Good weight ⟨34,19,4143582,14284244⟩ := join_good p56 p64

set_option maxRecDepth 30000 in
private theorem p73 : Good weight ⟨35,12,4738273,6795548⟩ := move_good p0 35

set_option maxRecDepth 30000 in
private theorem p74 : Good weight ⟨35,13,4605873,9327103⟩ := move_good p65 35

set_option maxRecDepth 30000 in
private theorem p75 : Good weight ⟨35,14,4566769,11493293⟩ := move_good p66 35

set_option maxRecDepth 30000 in
private theorem p76 : Good weight ⟨35,15,4679220,13546978⟩ := move_good p67 35

set_option maxRecDepth 30000 in
private theorem p77 : Good weight ⟨35,16,4961737,15102399⟩ := move_good p68 35

set_option maxRecDepth 30000 in
private theorem p78 : Good weight ⟨35,17,5199416,15897033⟩ := move_good p69 35

set_option maxRecDepth 30000 in
private theorem p79 : Good weight ⟨35,18,5749685,16437595⟩ := move_good p70 35

set_option maxRecDepth 30000 in
private theorem p80 : Good weight ⟨35,19,6290247,16987864⟩ := move_good p71 35

set_option maxRecDepth 30000 in
private theorem p81 : Good weight ⟨35,12,1664574,6795548⟩ := join_good p65 p73

set_option maxRecDepth 30000 in
private theorem p82 : Good weight ⟨35,13,1625470,9327103⟩ := join_good p66 p74

set_option maxRecDepth 30000 in
private theorem p83 : Good weight ⟨35,14,1737921,11493293⟩ := join_good p67 p75

set_option maxRecDepth 30000 in
private theorem p84 : Good weight ⟨35,15,2020438,13546978⟩ := join_good p68 p76

set_option maxRecDepth 30000 in
private theorem p85 : Good weight ⟨35,16,2258117,15102399⟩ := join_good p69 p77

set_option maxRecDepth 30000 in
private theorem p86 : Good weight ⟨35,17,2808386,15897033⟩ := join_good p70 p78

set_option maxRecDepth 30000 in
private theorem p87 : Good weight ⟨35,18,3348948,16437595⟩ := join_good p71 p79

set_option maxRecDepth 30000 in
private theorem p88 : Good weight ⟨35,19,4143582,16987864⟩ := join_good p72 p80

set_option maxRecDepth 30000 in
private theorem p89 : Good weight ⟨36,12,5037792,7095067⟩ := move_good p0 36

set_option maxRecDepth 30000 in
private theorem p90 : Good weight ⟨36,13,4905392,10036366⟩ := move_good p81 36

set_option maxRecDepth 30000 in
private theorem p91 : Good weight ⟨36,14,4866288,12567921⟩ := move_good p82 36

set_option maxRecDepth 30000 in
private theorem p92 : Good weight ⟨36,15,4978739,14734111⟩ := move_good p83 36

set_option maxRecDepth 30000 in
private theorem p93 : Good weight ⟨36,16,5261256,16787796⟩ := move_good p84 36

set_option maxRecDepth 30000 in
private theorem p94 : Good weight ⟨36,17,5498935,18343217⟩ := move_good p85 36

set_option maxRecDepth 30000 in
private theorem p95 : Good weight ⟨36,18,6049204,19137851⟩ := move_good p86 36

set_option maxRecDepth 30000 in
private theorem p96 : Good weight ⟨36,19,6589766,19678413⟩ := move_good p87 36

set_option maxRecDepth 30000 in
private theorem p97 : Good weight ⟨36,12,1664574,7095067⟩ := join_good p81 p89

set_option maxRecDepth 30000 in
private theorem p98 : Good weight ⟨36,13,1625470,10036366⟩ := join_good p82 p90

set_option maxRecDepth 30000 in
private theorem p99 : Good weight ⟨36,14,1737921,12567921⟩ := join_good p83 p91

set_option maxRecDepth 30000 in
private theorem p100 : Good weight ⟨36,15,2020438,14734111⟩ := join_good p84 p92

set_option maxRecDepth 30000 in
private theorem p101 : Good weight ⟨36,16,2258117,16787796⟩ := join_good p85 p93

set_option maxRecDepth 30000 in
private theorem p102 : Good weight ⟨36,17,2808386,18343217⟩ := join_good p86 p94

set_option maxRecDepth 30000 in
private theorem p103 : Good weight ⟨36,18,3348948,19137851⟩ := join_good p87 p95

set_option maxRecDepth 30000 in
private theorem p104 : Good weight ⟨36,19,4143582,19678413⟩ := join_good p88 p96

set_option maxRecDepth 30000 in
private theorem p105 : Good weight ⟨37,12,5529245,7586520⟩ := move_good p0 37

set_option maxRecDepth 30000 in
private theorem p106 : Good weight ⟨37,13,5396845,10827338⟩ := move_good p97 37

set_option maxRecDepth 30000 in
private theorem p107 : Good weight ⟨37,14,5357741,13768637⟩ := move_good p98 37

set_option maxRecDepth 30000 in
private theorem p108 : Good weight ⟨37,15,5470192,16300192⟩ := move_good p99 37

set_option maxRecDepth 30000 in
private theorem p109 : Good weight ⟨37,16,5752709,18466382⟩ := move_good p100 37

set_option maxRecDepth 30000 in
private theorem p110 : Good weight ⟨37,17,5990388,20520067⟩ := move_good p101 37

set_option maxRecDepth 30000 in
private theorem p111 : Good weight ⟨37,18,6540657,22075488⟩ := move_good p102 37

set_option maxRecDepth 30000 in
private theorem p112 : Good weight ⟨37,19,7081219,22870122⟩ := move_good p103 37

set_option maxRecDepth 30000 in
private theorem p113 : Good weight ⟨37,12,1664574,7586520⟩ := join_good p97 p105

set_option maxRecDepth 30000 in
private theorem p114 : Good weight ⟨37,13,1625470,10827338⟩ := join_good p98 p106

set_option maxRecDepth 30000 in
private theorem p115 : Good weight ⟨37,14,1737921,13768637⟩ := join_good p99 p107

set_option maxRecDepth 30000 in
private theorem p116 : Good weight ⟨37,15,2020438,16300192⟩ := join_good p100 p108

set_option maxRecDepth 30000 in
private theorem p117 : Good weight ⟨37,16,2258117,18466382⟩ := join_good p101 p109

set_option maxRecDepth 30000 in
private theorem p118 : Good weight ⟨37,17,2808386,20520067⟩ := join_good p102 p110

set_option maxRecDepth 30000 in
private theorem p119 : Good weight ⟨37,18,3348948,22075488⟩ := join_good p103 p111

set_option maxRecDepth 30000 in
private theorem p120 : Good weight ⟨37,19,4143582,22870122⟩ := join_good p104 p112

set_option maxRecDepth 30000 in
private theorem p121 : Good weight ⟨38,12,6074581,8131856⟩ := move_good p0 38

set_option maxRecDepth 30000 in
private theorem p122 : Good weight ⟨38,13,5942181,11864127⟩ := move_good p113 38

set_option maxRecDepth 30000 in
private theorem p123 : Good weight ⟨38,14,5903077,15104945⟩ := move_good p114 38

set_option maxRecDepth 30000 in
private theorem p124 : Good weight ⟨38,15,6015528,18046244⟩ := move_good p115 38

set_option maxRecDepth 30000 in
private theorem p125 : Good weight ⟨38,16,6298045,20577799⟩ := move_good p116 38

set_option maxRecDepth 30000 in
private theorem p126 : Good weight ⟨38,17,6535724,22743989⟩ := move_good p117 38

set_option maxRecDepth 30000 in
private theorem p127 : Good weight ⟨38,18,7085993,24797674⟩ := move_good p118 38

set_option maxRecDepth 30000 in
private theorem p128 : Good weight ⟨38,19,7626555,26353095⟩ := move_good p119 38

set_option maxRecDepth 30000 in
private theorem p129 : Good weight ⟨38,12,1664574,8131856⟩ := join_good p113 p121

set_option maxRecDepth 30000 in
private theorem p130 : Good weight ⟨38,13,1625470,11864127⟩ := join_good p114 p122

set_option maxRecDepth 30000 in
private theorem p131 : Good weight ⟨38,14,1737921,15104945⟩ := join_good p115 p123

set_option maxRecDepth 30000 in
private theorem p132 : Good weight ⟨38,15,2020438,18046244⟩ := join_good p116 p124

set_option maxRecDepth 30000 in
private theorem p133 : Good weight ⟨38,16,2258117,20577799⟩ := join_good p117 p125

set_option maxRecDepth 30000 in
private theorem p134 : Good weight ⟨38,17,2808386,22743989⟩ := join_good p118 p126

set_option maxRecDepth 30000 in
private theorem p135 : Good weight ⟨38,18,3348948,24797674⟩ := join_good p119 p127

set_option maxRecDepth 30000 in
private theorem p136 : Good weight ⟨38,19,4143582,26353095⟩ := join_good p120 p128

set_option maxRecDepth 30000 in
private theorem p137 : Good weight ⟨39,12,6268987,8326262⟩ := move_good p0 39

set_option maxRecDepth 30000 in
private theorem p138 : Good weight ⟨39,13,6136587,12603869⟩ := move_good p129 39

set_option maxRecDepth 30000 in
private theorem p139 : Good weight ⟨39,14,6097483,16336140⟩ := move_good p130 39

set_option maxRecDepth 30000 in
private theorem p140 : Good weight ⟨39,15,6209934,19576958⟩ := move_good p131 39

set_option maxRecDepth 30000 in
private theorem p141 : Good weight ⟨39,16,6492451,22518257⟩ := move_good p132 39

set_option maxRecDepth 30000 in
private theorem p142 : Good weight ⟨39,17,6730130,25049812⟩ := move_good p133 39

set_option maxRecDepth 30000 in
private theorem p143 : Good weight ⟨39,18,7280399,27216002⟩ := move_good p134 39

set_option maxRecDepth 30000 in
private theorem p144 : Good weight ⟨39,19,7820961,29269687⟩ := move_good p135 39

set_option maxRecDepth 30000 in
private theorem p145 : Good weight ⟨39,12,1664574,8326262⟩ := join_good p129 p137

set_option maxRecDepth 30000 in
private theorem p146 : Good weight ⟨39,13,1625470,12603869⟩ := join_good p130 p138

set_option maxRecDepth 30000 in
private theorem p147 : Good weight ⟨39,14,1737921,16336140⟩ := join_good p131 p139

set_option maxRecDepth 30000 in
private theorem p148 : Good weight ⟨39,15,2020438,19576958⟩ := join_good p132 p140

set_option maxRecDepth 30000 in
private theorem p149 : Good weight ⟨39,16,2258117,22518257⟩ := join_good p133 p141

set_option maxRecDepth 30000 in
private theorem p150 : Good weight ⟨39,17,2808386,25049812⟩ := join_good p134 p142

set_option maxRecDepth 30000 in
private theorem p151 : Good weight ⟨39,18,3348948,27216002⟩ := join_good p135 p143

set_option maxRecDepth 30000 in
private theorem p152 : Good weight ⟨39,19,4143582,29269687⟩ := join_good p136 p144

set_option maxRecDepth 30000 in
private theorem p153 : Good weight ⟨40,12,7342238,9399513⟩ := move_good p0 40

set_option maxRecDepth 30000 in
private theorem p154 : Good weight ⟨40,13,7209838,13871526⟩ := move_good p145 40

set_option maxRecDepth 30000 in
private theorem p155 : Good weight ⟨40,14,7170734,18149133⟩ := move_good p146 40

set_option maxRecDepth 30000 in
private theorem p156 : Good weight ⟨40,15,7283185,21881404⟩ := move_good p147 40

set_option maxRecDepth 30000 in
private theorem p157 : Good weight ⟨40,16,7565702,25122222⟩ := move_good p148 40

set_option maxRecDepth 30000 in
private theorem p158 : Good weight ⟨40,17,7803381,28063521⟩ := move_good p149 40

set_option maxRecDepth 30000 in
private theorem p159 : Good weight ⟨40,18,8353650,30595076⟩ := move_good p150 40

set_option maxRecDepth 30000 in
private theorem p160 : Good weight ⟨40,19,8894212,32761266⟩ := move_good p151 40

set_option maxRecDepth 30000 in
private theorem p161 : Good weight ⟨40,12,1664574,9399513⟩ := join_good p145 p153

set_option maxRecDepth 30000 in
private theorem p162 : Good weight ⟨40,13,1625470,13871526⟩ := join_good p146 p154

set_option maxRecDepth 30000 in
private theorem p163 : Good weight ⟨40,14,1737921,18149133⟩ := join_good p147 p155

set_option maxRecDepth 30000 in
private theorem p164 : Good weight ⟨40,15,2020438,21881404⟩ := join_good p148 p156

set_option maxRecDepth 30000 in
private theorem p165 : Good weight ⟨40,16,2258117,25122222⟩ := join_good p149 p157

set_option maxRecDepth 30000 in
private theorem p166 : Good weight ⟨40,17,2808386,28063521⟩ := join_good p150 p158

set_option maxRecDepth 30000 in
private theorem p167 : Good weight ⟨40,18,3348948,30595076⟩ := join_good p151 p159

set_option maxRecDepth 30000 in
private theorem p168 : Good weight ⟨40,19,4143582,32761266⟩ := join_good p152 p160

set_option maxRecDepth 30000 in
private theorem p169 : Good weight ⟨41,12,7578174,9635449⟩ := move_good p0 41

set_option maxRecDepth 30000 in
private theorem p170 : Good weight ⟨41,13,7445774,15180713⟩ := move_good p161 41

set_option maxRecDepth 30000 in
private theorem p171 : Good weight ⟨41,14,7406670,19652726⟩ := move_good p162 41

set_option maxRecDepth 30000 in
private theorem p172 : Good weight ⟨41,15,7519121,23930333⟩ := move_good p163 41

set_option maxRecDepth 30000 in
private theorem p173 : Good weight ⟨41,16,7801638,27662604⟩ := move_good p164 41

set_option maxRecDepth 30000 in
private theorem p174 : Good weight ⟨41,17,8039317,30903422⟩ := move_good p165 41

set_option maxRecDepth 30000 in
private theorem p175 : Good weight ⟨41,18,8589586,33844721⟩ := move_good p166 41

set_option maxRecDepth 30000 in
private theorem p176 : Good weight ⟨41,19,9130148,36376276⟩ := move_good p167 41

set_option maxRecDepth 30000 in
private theorem p177 : Good weight ⟨41,12,1664574,9635449⟩ := join_good p161 p169

set_option maxRecDepth 30000 in
private theorem p178 : Good weight ⟨41,13,1625470,15180713⟩ := join_good p162 p170

set_option maxRecDepth 30000 in
private theorem p179 : Good weight ⟨41,14,1737921,19652726⟩ := join_good p163 p171

set_option maxRecDepth 30000 in
private theorem p180 : Good weight ⟨41,15,2020438,23930333⟩ := join_good p164 p172

set_option maxRecDepth 30000 in
private theorem p181 : Good weight ⟨41,16,2258117,27662604⟩ := join_good p165 p173

set_option maxRecDepth 30000 in
private theorem p182 : Good weight ⟨41,17,2808386,30903422⟩ := join_good p166 p174

set_option maxRecDepth 30000 in
private theorem p183 : Good weight ⟨41,18,3348948,33844721⟩ := join_good p167 p175

set_option maxRecDepth 30000 in
private theorem p184 : Good weight ⟨41,19,4143582,36376276⟩ := join_good p168 p176

set_option maxRecDepth 30000 in
private theorem p185 : Good weight ⟨42,12,8072551,10129826⟩ := move_good p0 42

set_option maxRecDepth 30000 in
private theorem p186 : Good weight ⟨42,13,7940151,15911026⟩ := move_good p177 42

set_option maxRecDepth 30000 in
private theorem p187 : Good weight ⟨42,14,7901047,21456290⟩ := move_good p178 42

set_option maxRecDepth 30000 in
private theorem p188 : Good weight ⟨42,15,8013498,25928303⟩ := move_good p179 42

set_option maxRecDepth 30000 in
private theorem p189 : Good weight ⟨42,16,8296015,30205910⟩ := move_good p180 42

set_option maxRecDepth 30000 in
private theorem p190 : Good weight ⟨42,17,8533694,33938181⟩ := move_good p181 42

set_option maxRecDepth 30000 in
private theorem p191 : Good weight ⟨42,18,9083963,37178999⟩ := move_good p182 42

set_option maxRecDepth 30000 in
private theorem p192 : Good weight ⟨42,19,9624525,40120298⟩ := move_good p183 42

set_option maxRecDepth 30000 in
private theorem p193 : Good weight ⟨42,12,1664574,10129826⟩ := join_good p177 p185

set_option maxRecDepth 30000 in
private theorem p194 : Good weight ⟨42,13,1625470,15911026⟩ := join_good p178 p186

set_option maxRecDepth 30000 in
private theorem p195 : Good weight ⟨42,14,1737921,21456290⟩ := join_good p179 p187

set_option maxRecDepth 30000 in
private theorem p196 : Good weight ⟨42,15,2020438,25928303⟩ := join_good p180 p188

set_option maxRecDepth 30000 in
private theorem p197 : Good weight ⟨42,16,2258117,30205910⟩ := join_good p181 p189

set_option maxRecDepth 30000 in
private theorem p198 : Good weight ⟨42,17,2808386,33938181⟩ := join_good p182 p190

set_option maxRecDepth 30000 in
private theorem p199 : Good weight ⟨42,18,3348948,37178999⟩ := join_good p183 p191

set_option maxRecDepth 30000 in
private theorem p200 : Good weight ⟨42,19,4143582,40120298⟩ := join_good p184 p192

set_option maxRecDepth 30000 in
private theorem p201 : Good weight ⟨43,12,8331304,10388579⟩ := move_good p0 43

set_option maxRecDepth 30000 in
private theorem p202 : Good weight ⟨43,13,8198904,16664156⟩ := move_good p193 43

set_option maxRecDepth 30000 in
private theorem p203 : Good weight ⟨43,14,8159800,22445356⟩ := move_good p194 43

set_option maxRecDepth 30000 in
private theorem p204 : Good weight ⟨43,15,8272251,27990620⟩ := move_good p195 43

set_option maxRecDepth 30000 in
private theorem p205 : Good weight ⟨43,16,8554768,32462633⟩ := move_good p196 43

set_option maxRecDepth 30000 in
private theorem p206 : Good weight ⟨43,17,8792447,36740240⟩ := move_good p197 43

set_option maxRecDepth 30000 in
private theorem p207 : Good weight ⟨43,18,9342716,40472511⟩ := move_good p198 43

set_option maxRecDepth 30000 in
private theorem p208 : Good weight ⟨43,19,9883278,43713329⟩ := move_good p199 43

set_option maxRecDepth 30000 in
private theorem p209 : Good weight ⟨43,12,1664574,10388579⟩ := join_good p193 p201

set_option maxRecDepth 30000 in
private theorem p210 : Good weight ⟨43,13,1625470,16664156⟩ := join_good p194 p202

set_option maxRecDepth 30000 in
private theorem p211 : Good weight ⟨43,14,1737921,22445356⟩ := join_good p195 p203

set_option maxRecDepth 30000 in
private theorem p212 : Good weight ⟨43,15,2020438,27990620⟩ := join_good p196 p204

set_option maxRecDepth 30000 in
private theorem p213 : Good weight ⟨43,16,2258117,32462633⟩ := join_good p197 p205

set_option maxRecDepth 30000 in
private theorem p214 : Good weight ⟨43,17,2808386,36740240⟩ := join_good p198 p206

set_option maxRecDepth 30000 in
private theorem p215 : Good weight ⟨43,18,3348948,40472511⟩ := join_good p199 p207

set_option maxRecDepth 30000 in
private theorem p216 : Good weight ⟨43,19,4143582,43713329⟩ := join_good p200 p208

set_option maxRecDepth 30000 in
private theorem p217 : Good weight ⟨44,12,10055805,12113080⟩ := move_good p0 44

set_option maxRecDepth 30000 in
private theorem p218 : Good weight ⟨44,13,9923405,18647410⟩ := move_good p209 44

set_option maxRecDepth 30000 in
private theorem p219 : Good weight ⟨44,14,9884301,24922987⟩ := move_good p210 44

set_option maxRecDepth 30000 in
private theorem p220 : Good weight ⟨44,15,9996752,30704187⟩ := move_good p211 44

set_option maxRecDepth 30000 in
private theorem p221 : Good weight ⟨44,16,10279269,36249451⟩ := move_good p212 44

set_option maxRecDepth 30000 in
private theorem p222 : Good weight ⟨44,17,10516948,40721464⟩ := move_good p213 44

set_option maxRecDepth 30000 in
private theorem p223 : Good weight ⟨44,18,11067217,44999071⟩ := move_good p214 44

set_option maxRecDepth 30000 in
private theorem p224 : Good weight ⟨44,19,11607779,48731342⟩ := move_good p215 44

set_option maxRecDepth 30000 in
private theorem p225 : Good weight ⟨44,12,1664574,12113080⟩ := join_good p209 p217

set_option maxRecDepth 30000 in
private theorem p226 : Good weight ⟨44,13,1625470,18647410⟩ := join_good p210 p218

set_option maxRecDepth 30000 in
private theorem p227 : Good weight ⟨44,14,1737921,24922987⟩ := join_good p211 p219

set_option maxRecDepth 30000 in
private theorem p228 : Good weight ⟨44,15,2020438,30704187⟩ := join_good p212 p220

set_option maxRecDepth 30000 in
private theorem p229 : Good weight ⟨44,16,2258117,36249451⟩ := join_good p213 p221

set_option maxRecDepth 30000 in
private theorem p230 : Good weight ⟨44,17,2808386,40721464⟩ := join_good p214 p222

set_option maxRecDepth 30000 in
private theorem p231 : Good weight ⟨44,18,3348948,44999071⟩ := join_good p215 p223

set_option maxRecDepth 30000 in
private theorem p232 : Good weight ⟨44,19,4143582,48731342⟩ := join_good p216 p224

set_option maxRecDepth 30000 in
private theorem p233 : Good weight ⟨45,12,12101030,14158305⟩ := move_good p0 45

set_option maxRecDepth 30000 in
private theorem p234 : Good weight ⟨45,13,11968630,22417136⟩ := move_good p225 45

set_option maxRecDepth 30000 in
private theorem p235 : Good weight ⟨45,14,11929526,28951466⟩ := move_good p226 45

set_option maxRecDepth 30000 in
private theorem p236 : Good weight ⟨45,15,12041977,35227043⟩ := move_good p227 45

set_option maxRecDepth 30000 in
private theorem p237 : Good weight ⟨45,16,12324494,41008243⟩ := move_good p228 45

set_option maxRecDepth 30000 in
private theorem p238 : Good weight ⟨45,17,12562173,46553507⟩ := move_good p229 45

set_option maxRecDepth 30000 in
private theorem p239 : Good weight ⟨45,18,13112442,51025520⟩ := move_good p230 45

set_option maxRecDepth 30000 in
private theorem p240 : Good weight ⟨45,19,13653004,55303127⟩ := move_good p231 45

set_option maxRecDepth 30000 in
private theorem p241 : Good weight ⟨45,12,1664574,14158305⟩ := join_good p225 p233

set_option maxRecDepth 30000 in
private theorem p242 : Good weight ⟨45,13,1625470,22417136⟩ := join_good p226 p234

set_option maxRecDepth 30000 in
private theorem p243 : Good weight ⟨45,14,1737921,28951466⟩ := join_good p227 p235

set_option maxRecDepth 30000 in
private theorem p244 : Good weight ⟨45,15,2020438,35227043⟩ := join_good p228 p236

set_option maxRecDepth 30000 in
private theorem p245 : Good weight ⟨45,16,2258117,41008243⟩ := join_good p229 p237

set_option maxRecDepth 30000 in
private theorem p246 : Good weight ⟨45,17,2808386,46553507⟩ := join_good p230 p238

set_option maxRecDepth 30000 in
private theorem p247 : Good weight ⟨45,18,3348948,51025520⟩ := join_good p231 p239

set_option maxRecDepth 30000 in
private theorem p248 : Good weight ⟨45,19,4143582,55303127⟩ := join_good p232 p240

set_option maxRecDepth 30000 in
private theorem p249 : Good weight ⟨46,12,12860465,14917740⟩ := move_good p0 46

set_option maxRecDepth 30000 in
private theorem p250 : Good weight ⟨46,13,12728065,25221796⟩ := move_good p241 46

set_option maxRecDepth 30000 in
private theorem p251 : Good weight ⟨46,14,12688961,33480627⟩ := move_good p242 46

set_option maxRecDepth 30000 in
private theorem p252 : Good weight ⟨46,15,12801412,40014957⟩ := move_good p243 46

set_option maxRecDepth 30000 in
private theorem p253 : Good weight ⟨46,16,13083929,46290534⟩ := move_good p244 46

set_option maxRecDepth 30000 in
private theorem p254 : Good weight ⟨46,17,13321608,52071734⟩ := move_good p245 46

set_option maxRecDepth 30000 in
private theorem p255 : Good weight ⟨46,18,13871877,57616998⟩ := move_good p246 46

set_option maxRecDepth 30000 in
private theorem p256 : Good weight ⟨46,19,14412439,62089011⟩ := move_good p247 46

set_option maxRecDepth 30000 in
private theorem p257 : Good weight ⟨46,12,1664574,14917740⟩ := join_good p241 p249

set_option maxRecDepth 30000 in
private theorem p258 : Good weight ⟨46,13,1625470,25221796⟩ := join_good p242 p250

set_option maxRecDepth 30000 in
private theorem p259 : Good weight ⟨46,14,1737921,33480627⟩ := join_good p243 p251

set_option maxRecDepth 30000 in
private theorem p260 : Good weight ⟨46,15,2020438,40014957⟩ := join_good p244 p252

set_option maxRecDepth 30000 in
private theorem p261 : Good weight ⟨46,16,2258117,46290534⟩ := join_good p245 p253

set_option maxRecDepth 30000 in
private theorem p262 : Good weight ⟨46,17,2808386,52071734⟩ := join_good p246 p254

set_option maxRecDepth 30000 in
private theorem p263 : Good weight ⟨46,18,3348948,57616998⟩ := join_good p247 p255

set_option maxRecDepth 30000 in
private theorem p264 : Good weight ⟨46,19,4143582,62089011⟩ := join_good p248 p256

set_option maxRecDepth 30000 in
private theorem p265 : Good weight ⟨47,12,13255551,15312826⟩ := move_good p0 47

set_option maxRecDepth 30000 in
private theorem p266 : Good weight ⟨47,13,13123151,26376317⟩ := move_good p257 47

set_option maxRecDepth 30000 in
private theorem p267 : Good weight ⟨47,14,13084047,36680373⟩ := move_good p258 47

set_option maxRecDepth 30000 in
private theorem p268 : Good weight ⟨47,15,13196498,44939204⟩ := move_good p259 47

set_option maxRecDepth 30000 in
private theorem p269 : Good weight ⟨47,16,13479015,51473534⟩ := move_good p260 47

set_option maxRecDepth 30000 in
private theorem p270 : Good weight ⟨47,17,13716694,57749111⟩ := move_good p261 47

set_option maxRecDepth 30000 in
private theorem p271 : Good weight ⟨47,18,14266963,63530311⟩ := move_good p262 47

set_option maxRecDepth 30000 in
private theorem p272 : Good weight ⟨47,19,14807525,69075575⟩ := move_good p263 47

set_option maxRecDepth 30000 in
private theorem p273 : Good weight ⟨47,12,1664574,15312826⟩ := join_good p257 p265

set_option maxRecDepth 30000 in
private theorem p274 : Good weight ⟨47,13,1625470,26376317⟩ := join_good p258 p266

set_option maxRecDepth 30000 in
private theorem p275 : Good weight ⟨47,14,1737921,36680373⟩ := join_good p259 p267

set_option maxRecDepth 30000 in
private theorem p276 : Good weight ⟨47,15,2020438,44939204⟩ := join_good p260 p268

set_option maxRecDepth 30000 in
private theorem p277 : Good weight ⟨47,16,2258117,51473534⟩ := join_good p261 p269

set_option maxRecDepth 30000 in
private theorem p278 : Good weight ⟨47,17,2808386,57749111⟩ := join_good p262 p270

set_option maxRecDepth 30000 in
private theorem p279 : Good weight ⟨47,18,3348948,63530311⟩ := join_good p263 p271

set_option maxRecDepth 30000 in
private theorem p280 : Good weight ⟨47,19,4143582,69075575⟩ := join_good p264 p272

set_option maxRecDepth 30000 in
private theorem p281 : Good weight ⟨48,12,14077372,16134647⟩ := move_good p0 48

set_option maxRecDepth 30000 in
private theorem p282 : Good weight ⟨48,13,13944972,27593224⟩ := move_good p273 48

set_option maxRecDepth 30000 in
private theorem p283 : Good weight ⟨48,14,13905868,38656715⟩ := move_good p274 48

set_option maxRecDepth 30000 in
private theorem p284 : Good weight ⟨48,15,14018319,48960771⟩ := move_good p275 48

set_option maxRecDepth 30000 in
private theorem p285 : Good weight ⟨48,16,14300836,57219602⟩ := move_good p276 48

set_option maxRecDepth 30000 in
private theorem p286 : Good weight ⟨48,17,14538515,63753932⟩ := move_good p277 48

set_option maxRecDepth 30000 in
private theorem p287 : Good weight ⟨48,18,15088784,70029509⟩ := move_good p278 48

set_option maxRecDepth 30000 in
private theorem p288 : Good weight ⟨48,19,15629346,75810709⟩ := move_good p279 48

set_option maxRecDepth 30000 in
private theorem p289 : Good weight ⟨48,12,1664574,16134647⟩ := join_good p273 p281

set_option maxRecDepth 30000 in
private theorem p290 : Good weight ⟨48,13,1625470,27593224⟩ := join_good p274 p282

set_option maxRecDepth 30000 in
private theorem p291 : Good weight ⟨48,14,1737921,38656715⟩ := join_good p275 p283

set_option maxRecDepth 30000 in
private theorem p292 : Good weight ⟨48,15,2020438,48960771⟩ := join_good p276 p284

set_option maxRecDepth 30000 in
private theorem p293 : Good weight ⟨48,16,2258117,57219602⟩ := join_good p277 p285

set_option maxRecDepth 30000 in
private theorem p294 : Good weight ⟨48,17,2808386,63753932⟩ := join_good p278 p286

set_option maxRecDepth 30000 in
private theorem p295 : Good weight ⟨48,18,3348948,70029509⟩ := join_good p279 p287

set_option maxRecDepth 30000 in
private theorem p296 : Good weight ⟨48,19,4143582,75810709⟩ := join_good p280 p288

set_option maxRecDepth 30000 in
private theorem p297 : Good weight ⟨49,12,15392010,17449285⟩ := move_good p0 49

set_option maxRecDepth 30000 in
private theorem p298 : Good weight ⟨49,13,15259610,29729683⟩ := move_good p289 49

set_option maxRecDepth 30000 in
private theorem p299 : Good weight ⟨49,14,15220506,41188260⟩ := move_good p290 49

set_option maxRecDepth 30000 in
private theorem p300 : Good weight ⟨49,15,15332957,52251751⟩ := move_good p291 49

set_option maxRecDepth 30000 in
private theorem p301 : Good weight ⟨49,16,15615474,62555807⟩ := move_good p292 49

set_option maxRecDepth 30000 in
private theorem p302 : Good weight ⟨49,17,15853153,70814638⟩ := move_good p293 49

set_option maxRecDepth 30000 in
private theorem p303 : Good weight ⟨49,18,16403422,77348968⟩ := move_good p294 49

set_option maxRecDepth 30000 in
private theorem p304 : Good weight ⟨49,19,16943984,83624545⟩ := move_good p295 49

set_option maxRecDepth 30000 in
private theorem p305 : Good weight ⟨49,12,1664574,17449285⟩ := join_good p289 p297

set_option maxRecDepth 30000 in
private theorem p306 : Good weight ⟨49,13,1625470,29729683⟩ := join_good p290 p298

set_option maxRecDepth 30000 in
private theorem p307 : Good weight ⟨49,14,1737921,41188260⟩ := join_good p291 p299

set_option maxRecDepth 30000 in
private theorem p308 : Good weight ⟨49,15,2020438,52251751⟩ := join_good p292 p300

set_option maxRecDepth 30000 in
private theorem p309 : Good weight ⟨49,16,2258117,62555807⟩ := join_good p293 p301

set_option maxRecDepth 30000 in
private theorem p310 : Good weight ⟨49,17,2808386,70814638⟩ := join_good p294 p302

set_option maxRecDepth 30000 in
private theorem p311 : Good weight ⟨49,18,3348948,77348968⟩ := join_good p295 p303

set_option maxRecDepth 30000 in
private theorem p312 : Good weight ⟨49,19,4143582,83624545⟩ := join_good p296 p304

set_option maxRecDepth 30000 in
private theorem p313 : Good weight ⟨50,12,15852818,17910093⟩ := move_good p0 50

set_option maxRecDepth 30000 in
private theorem p314 : Good weight ⟨50,13,15720418,31505129⟩ := move_good p305 50

set_option maxRecDepth 30000 in
private theorem p315 : Good weight ⟨50,14,15681314,43785527⟩ := move_good p306 50

set_option maxRecDepth 30000 in
private theorem p316 : Good weight ⟨50,15,15793765,55244104⟩ := move_good p307 50

set_option maxRecDepth 30000 in
private theorem p317 : Good weight ⟨50,16,16076282,66307595⟩ := move_good p308 50

set_option maxRecDepth 30000 in
private theorem p318 : Good weight ⟨50,17,16313961,76611651⟩ := move_good p309 50

set_option maxRecDepth 30000 in
private theorem p319 : Good weight ⟨50,18,16864230,84870482⟩ := move_good p310 50

set_option maxRecDepth 30000 in
private theorem p320 : Good weight ⟨50,19,17404792,91404812⟩ := move_good p311 50

set_option maxRecDepth 30000 in
private theorem p321 : Good weight ⟨50,12,1664574,17910093⟩ := join_good p305 p313

set_option maxRecDepth 30000 in
private theorem p322 : Good weight ⟨50,13,1625470,31505129⟩ := join_good p306 p314

set_option maxRecDepth 30000 in
private theorem p323 : Good weight ⟨50,14,1737921,43785527⟩ := join_good p307 p315

set_option maxRecDepth 30000 in
private theorem p324 : Good weight ⟨50,15,2020438,55244104⟩ := join_good p308 p316

set_option maxRecDepth 30000 in
private theorem p325 : Good weight ⟨50,16,2258117,66307595⟩ := join_good p309 p317

set_option maxRecDepth 30000 in
private theorem p326 : Good weight ⟨50,17,2808386,76611651⟩ := join_good p310 p318

set_option maxRecDepth 30000 in
private theorem p327 : Good weight ⟨50,18,3348948,84870482⟩ := join_good p311 p319

set_option maxRecDepth 30000 in
private theorem p328 : Good weight ⟨50,19,4143582,91404812⟩ := join_good p312 p320

set_option maxRecDepth 30000 in
private theorem p329 : Good weight ⟨51,13,18202599,34448118⟩ := move_good p321 51

set_option maxRecDepth 30000 in
private theorem p330 : Good weight ⟨51,14,18163495,48043154⟩ := move_good p322 51

set_option maxRecDepth 30000 in
private theorem p331 : Good weight ⟨51,15,18275946,60323552⟩ := move_good p323 51

set_option maxRecDepth 30000 in
private theorem p332 : Good weight ⟨51,16,18558463,71782129⟩ := move_good p324 51

set_option maxRecDepth 30000 in
private theorem p333 : Good weight ⟨51,17,18796142,82845620⟩ := move_good p325 51

set_option maxRecDepth 30000 in
private theorem p334 : Good weight ⟨51,18,19346411,93149676⟩ := move_good p326 51

set_option maxRecDepth 30000 in
private theorem p335 : Good weight ⟨51,19,19886973,101408507⟩ := move_good p327 51

set_option maxRecDepth 30000 in
private theorem p336 : Good weight ⟨51,13,1625470,34448118⟩ := join_good p322 p329

set_option maxRecDepth 30000 in
private theorem p337 : Good weight ⟨51,14,1737921,48043154⟩ := join_good p323 p330

set_option maxRecDepth 30000 in
private theorem p338 : Good weight ⟨51,15,2020438,60323552⟩ := join_good p324 p331

set_option maxRecDepth 30000 in
private theorem p339 : Good weight ⟨51,16,2258117,71782129⟩ := join_good p325 p332

set_option maxRecDepth 30000 in
private theorem p340 : Good weight ⟨51,17,2808386,82845620⟩ := join_good p326 p333

set_option maxRecDepth 30000 in
private theorem p341 : Good weight ⟨51,18,3348948,93149676⟩ := join_good p327 p334

set_option maxRecDepth 30000 in
private theorem p342 : Good weight ⟨51,19,4143582,101408507⟩ := join_good p328 p335

set_option maxRecDepth 30000 in
private theorem p343 : Good weight ⟨52,13,19841534,36087053⟩ := move_good p321 52

set_option maxRecDepth 30000 in
private theorem p344 : Good weight ⟨52,14,19802430,52625078⟩ := move_good p336 52

set_option maxRecDepth 30000 in
private theorem p345 : Good weight ⟨52,15,19914881,66220114⟩ := move_good p337 52

set_option maxRecDepth 30000 in
private theorem p346 : Good weight ⟨52,16,20197398,78500512⟩ := move_good p338 52

set_option maxRecDepth 30000 in
private theorem p347 : Good weight ⟨52,17,20435077,89959089⟩ := move_good p339 52

set_option maxRecDepth 30000 in
private theorem p348 : Good weight ⟨52,18,20985346,101022580⟩ := move_good p340 52

set_option maxRecDepth 30000 in
private theorem p349 : Good weight ⟨52,19,21525908,111326636⟩ := move_good p341 52

set_option maxRecDepth 30000 in
private theorem p350 : Good weight ⟨52,13,1625470,36087053⟩ := join_good p336 p343

set_option maxRecDepth 30000 in
private theorem p351 : Good weight ⟨52,14,1737921,52625078⟩ := join_good p337 p344

set_option maxRecDepth 30000 in
private theorem p352 : Good weight ⟨52,15,2020438,66220114⟩ := join_good p338 p345

set_option maxRecDepth 30000 in
private theorem p353 : Good weight ⟨52,16,2258117,78500512⟩ := join_good p339 p346

set_option maxRecDepth 30000 in
private theorem p354 : Good weight ⟨52,17,2808386,89959089⟩ := join_good p340 p347

set_option maxRecDepth 30000 in
private theorem p355 : Good weight ⟨52,18,3348948,101022580⟩ := join_good p341 p348

set_option maxRecDepth 30000 in
private theorem p356 : Good weight ⟨52,19,4143582,111326636⟩ := join_good p342 p349

set_option maxRecDepth 30000 in
private theorem p357 : Good weight ⟨53,13,21599368,37844887⟩ := move_good p321 53

set_option maxRecDepth 30000 in
private theorem p358 : Good weight ⟨53,14,21560264,56021847⟩ := move_good p350 53

set_option maxRecDepth 30000 in
private theorem p359 : Good weight ⟨53,15,21672715,72559872⟩ := move_good p351 53

set_option maxRecDepth 30000 in
private theorem p360 : Good weight ⟨53,16,21955232,86154908⟩ := move_good p352 53

set_option maxRecDepth 30000 in
private theorem p361 : Good weight ⟨53,17,22192911,98435306⟩ := move_good p353 53

set_option maxRecDepth 30000 in
private theorem p362 : Good weight ⟨53,18,22743180,109893883⟩ := move_good p354 53

set_option maxRecDepth 30000 in
private theorem p363 : Good weight ⟨53,19,23283742,120957374⟩ := move_good p355 53

set_option maxRecDepth 30000 in
private theorem p364 : Good weight ⟨53,13,1625470,37844887⟩ := join_good p350 p357

set_option maxRecDepth 30000 in
private theorem p365 : Good weight ⟨53,14,1737921,56021847⟩ := join_good p351 p358

set_option maxRecDepth 30000 in
private theorem p366 : Good weight ⟨53,15,2020438,72559872⟩ := join_good p352 p359

set_option maxRecDepth 30000 in
private theorem p367 : Good weight ⟨53,16,2258117,86154908⟩ := join_good p353 p360

set_option maxRecDepth 30000 in
private theorem p368 : Good weight ⟨53,17,2808386,98435306⟩ := join_good p354 p361

set_option maxRecDepth 30000 in
private theorem p369 : Good weight ⟨53,18,3348948,109893883⟩ := join_good p355 p362

set_option maxRecDepth 30000 in
private theorem p370 : Good weight ⟨53,19,4143582,120957374⟩ := join_good p356 p363

set_option maxRecDepth 30000 in
private theorem p371 : Good weight ⟨54,13,23481717,39727236⟩ := move_good p321 54

set_option maxRecDepth 30000 in
private theorem p372 : Good weight ⟨54,14,23442613,59662030⟩ := move_good p364 54

set_option maxRecDepth 30000 in
private theorem p373 : Good weight ⟨54,15,23555064,77838990⟩ := move_good p365 54

set_option maxRecDepth 30000 in
private theorem p374 : Good weight ⟨54,16,23837581,94377015⟩ := move_good p366 54

set_option maxRecDepth 30000 in
private theorem p375 : Good weight ⟨54,17,24075260,107972051⟩ := move_good p367 54

set_option maxRecDepth 30000 in
private theorem p376 : Good weight ⟨54,18,24625529,120252449⟩ := move_good p368 54

set_option maxRecDepth 30000 in
private theorem p377 : Good weight ⟨54,19,25166091,131711026⟩ := move_good p369 54

set_option maxRecDepth 30000 in
private theorem p378 : Good weight ⟨54,13,1625470,39727236⟩ := join_good p364 p371

set_option maxRecDepth 30000 in
private theorem p379 : Good weight ⟨54,14,1737921,59662030⟩ := join_good p365 p372

set_option maxRecDepth 30000 in
private theorem p380 : Good weight ⟨54,15,2020438,77838990⟩ := join_good p366 p373

set_option maxRecDepth 30000 in
private theorem p381 : Good weight ⟨54,16,2258117,94377015⟩ := join_good p367 p374

set_option maxRecDepth 30000 in
private theorem p382 : Good weight ⟨54,17,2808386,107972051⟩ := join_good p368 p375

set_option maxRecDepth 30000 in
private theorem p383 : Good weight ⟨54,18,3348948,120252449⟩ := join_good p369 p376

set_option maxRecDepth 30000 in
private theorem p384 : Good weight ⟨54,19,4143582,131711026⟩ := join_good p370 p377

set_option maxRecDepth 30000 in
private theorem p385 : Good weight ⟨55,13,24137826,40383345⟩ := move_good p321 55

set_option maxRecDepth 30000 in
private theorem p386 : Good weight ⟨55,14,24098722,62200488⟩ := move_good p378 55

set_option maxRecDepth 30000 in
private theorem p387 : Good weight ⟨55,15,24211173,82135282⟩ := move_good p379 55

set_option maxRecDepth 30000 in
private theorem p388 : Good weight ⟨55,16,24493690,100312242⟩ := move_good p380 55

set_option maxRecDepth 30000 in
private theorem p389 : Good weight ⟨55,17,24731369,116850267⟩ := move_good p381 55

set_option maxRecDepth 30000 in
private theorem p390 : Good weight ⟨55,18,25281638,130445303⟩ := move_good p382 55

set_option maxRecDepth 30000 in
private theorem p391 : Good weight ⟨55,19,25822200,142725701⟩ := move_good p383 55

set_option maxRecDepth 30000 in
private theorem p392 : Good weight ⟨55,13,1625470,40383345⟩ := join_good p378 p385

set_option maxRecDepth 30000 in
private theorem p393 : Good weight ⟨55,14,1737921,62200488⟩ := join_good p379 p386

set_option maxRecDepth 30000 in
private theorem p394 : Good weight ⟨55,15,2020438,82135282⟩ := join_good p380 p387

set_option maxRecDepth 30000 in
private theorem p395 : Good weight ⟨55,16,2258117,100312242⟩ := join_good p381 p388

set_option maxRecDepth 30000 in
private theorem p396 : Good weight ⟨55,17,2808386,116850267⟩ := join_good p382 p389

set_option maxRecDepth 30000 in
private theorem p397 : Good weight ⟨55,18,3348948,130445303⟩ := join_good p383 p390

set_option maxRecDepth 30000 in
private theorem p398 : Good weight ⟨55,19,4143582,142725701⟩ := join_good p384 p391

set_option maxRecDepth 30000 in
private theorem p399 : Good weight ⟨56,13,26195155,42440674⟩ := move_good p321 56

set_option maxRecDepth 30000 in
private theorem p400 : Good weight ⟨56,14,26156051,64913926⟩ := move_good p392 56

set_option maxRecDepth 30000 in
private theorem p401 : Good weight ⟨56,15,26268502,86731069⟩ := move_good p393 56

set_option maxRecDepth 30000 in
private theorem p402 : Good weight ⟨56,16,26551019,106665863⟩ := move_good p394 56

set_option maxRecDepth 30000 in
private theorem p403 : Good weight ⟨56,17,26788698,124842823⟩ := move_good p395 56

set_option maxRecDepth 30000 in
private theorem p404 : Good weight ⟨56,18,27338967,141380848⟩ := move_good p396 56

set_option maxRecDepth 30000 in
private theorem p405 : Good weight ⟨56,19,27879529,154975884⟩ := move_good p397 56

set_option maxRecDepth 30000 in
private theorem p406 : Good weight ⟨56,13,1625470,42440674⟩ := join_good p392 p399

set_option maxRecDepth 30000 in
private theorem p407 : Good weight ⟨56,14,1737921,64913926⟩ := join_good p393 p400

set_option maxRecDepth 30000 in
private theorem p408 : Good weight ⟨56,15,2020438,86731069⟩ := join_good p394 p401

set_option maxRecDepth 30000 in
private theorem p409 : Good weight ⟨56,16,2258117,106665863⟩ := join_good p395 p402

set_option maxRecDepth 30000 in
private theorem p410 : Good weight ⟨56,17,2808386,124842823⟩ := join_good p396 p403

set_option maxRecDepth 30000 in
private theorem p411 : Good weight ⟨56,18,3348948,141380848⟩ := join_good p397 p404

set_option maxRecDepth 30000 in
private theorem p412 : Good weight ⟨56,19,4143582,154975884⟩ := join_good p398 p405

set_option maxRecDepth 30000 in
private theorem p413 : Good weight ⟨57,13,27643072,43888591⟩ := move_good p321 57

set_option maxRecDepth 30000 in
private theorem p414 : Good weight ⟨57,14,27603968,68419172⟩ := move_good p406 57

set_option maxRecDepth 30000 in
private theorem p415 : Good weight ⟨57,15,27716419,90892424⟩ := move_good p407 57

set_option maxRecDepth 30000 in
private theorem p416 : Good weight ⟨57,16,27998936,112709567⟩ := move_good p408 57

set_option maxRecDepth 30000 in
private theorem p417 : Good weight ⟨57,17,28236615,132644361⟩ := move_good p409 57

set_option maxRecDepth 30000 in
private theorem p418 : Good weight ⟨57,18,28786884,150821321⟩ := move_good p410 57

set_option maxRecDepth 30000 in
private theorem p419 : Good weight ⟨57,19,29327446,167359346⟩ := move_good p411 57

set_option maxRecDepth 30000 in
private theorem p420 : Good weight ⟨57,13,1625470,43888591⟩ := join_good p406 p413

set_option maxRecDepth 30000 in
private theorem p421 : Good weight ⟨57,14,1737921,68419172⟩ := join_good p407 p414

set_option maxRecDepth 30000 in
private theorem p422 : Good weight ⟨57,15,2020438,90892424⟩ := join_good p408 p415

set_option maxRecDepth 30000 in
private theorem p423 : Good weight ⟨57,16,2258117,112709567⟩ := join_good p409 p416

set_option maxRecDepth 30000 in
private theorem p424 : Good weight ⟨57,17,2808386,132644361⟩ := join_good p410 p417

set_option maxRecDepth 30000 in
private theorem p425 : Good weight ⟨57,18,3348948,150821321⟩ := join_good p411 p418

set_option maxRecDepth 30000 in
private theorem p426 : Good weight ⟨57,19,4143582,167359346⟩ := join_good p412 p419

set_option maxRecDepth 30000 in
private theorem p427 : Good weight ⟨58,13,28390607,44636126⟩ := move_good p321 58

set_option maxRecDepth 30000 in
private theorem p428 : Good weight ⟨58,14,28351503,70614624⟩ := move_good p420 58

set_option maxRecDepth 30000 in
private theorem p429 : Good weight ⟨58,15,28463954,95145205⟩ := move_good p421 58

set_option maxRecDepth 30000 in
private theorem p430 : Good weight ⟨58,16,28746471,117618457⟩ := move_good p422 58

set_option maxRecDepth 30000 in
private theorem p431 : Good weight ⟨58,17,28984150,139435600⟩ := move_good p423 58

set_option maxRecDepth 30000 in
private theorem p432 : Good weight ⟨58,18,29534419,159370394⟩ := move_good p424 58

set_option maxRecDepth 30000 in
private theorem p433 : Good weight ⟨58,19,30074981,177547354⟩ := move_good p425 58

set_option maxRecDepth 30000 in
private theorem p434 : Good weight ⟨58,13,1625470,44636126⟩ := join_good p420 p427

set_option maxRecDepth 30000 in
private theorem p435 : Good weight ⟨58,14,1737921,70614624⟩ := join_good p421 p428

set_option maxRecDepth 30000 in
private theorem p436 : Good weight ⟨58,15,2020438,95145205⟩ := join_good p422 p429

set_option maxRecDepth 30000 in
private theorem p437 : Good weight ⟨58,16,2258117,117618457⟩ := join_good p423 p430

set_option maxRecDepth 30000 in
private theorem p438 : Good weight ⟨58,17,2808386,139435600⟩ := join_good p424 p431

set_option maxRecDepth 30000 in
private theorem p439 : Good weight ⟨58,18,3348948,159370394⟩ := join_good p425 p432

set_option maxRecDepth 30000 in
private theorem p440 : Good weight ⟨58,19,4143582,177547354⟩ := join_good p426 p433

set_option maxRecDepth 30000 in
private theorem p441 : Good weight ⟨59,13,32373119,48618638⟩ := move_good p321 59

set_option maxRecDepth 30000 in
private theorem p442 : Good weight ⟨59,14,32334015,75344671⟩ := move_good p434 59

set_option maxRecDepth 30000 in
private theorem p443 : Good weight ⟨59,15,32446466,101323169⟩ := move_good p435 59

set_option maxRecDepth 30000 in
private theorem p444 : Good weight ⟨59,16,32728983,125853750⟩ := move_good p436 59

set_option maxRecDepth 30000 in
private theorem p445 : Good weight ⟨59,17,32966662,148327002⟩ := move_good p437 59

set_option maxRecDepth 30000 in
private theorem p446 : Good weight ⟨59,18,33516931,170144145⟩ := move_good p438 59

set_option maxRecDepth 30000 in
private theorem p447 : Good weight ⟨59,19,34057493,190078939⟩ := move_good p439 59

set_option maxRecDepth 30000 in
private theorem p448 : Good weight ⟨59,13,1625470,48618638⟩ := join_good p434 p441

set_option maxRecDepth 30000 in
private theorem p449 : Good weight ⟨59,14,1737921,75344671⟩ := join_good p435 p442

set_option maxRecDepth 30000 in
private theorem p450 : Good weight ⟨59,15,2020438,101323169⟩ := join_good p436 p443

set_option maxRecDepth 30000 in
private theorem p451 : Good weight ⟨59,16,2258117,125853750⟩ := join_good p437 p444

set_option maxRecDepth 30000 in
private theorem p452 : Good weight ⟨59,17,2808386,148327002⟩ := join_good p438 p445

set_option maxRecDepth 30000 in
private theorem p453 : Good weight ⟨59,18,3348948,170144145⟩ := join_good p439 p446

set_option maxRecDepth 30000 in
private theorem p454 : Good weight ⟨59,19,4143582,190078939⟩ := join_good p440 p447

set_option maxRecDepth 30000 in
private theorem p455 : Good weight ⟨60,13,38676549,54922068⟩ := move_good p321 60

set_option maxRecDepth 30000 in
private theorem p456 : Good weight ⟨60,14,38637445,85630613⟩ := move_good p448 60

set_option maxRecDepth 30000 in
private theorem p457 : Good weight ⟨60,15,38749896,112356646⟩ := move_good p449 60

set_option maxRecDepth 30000 in
private theorem p458 : Good weight ⟨60,16,39032413,138335144⟩ := move_good p450 60

set_option maxRecDepth 30000 in
private theorem p459 : Good weight ⟨60,17,39270092,162865725⟩ := move_good p451 60

set_option maxRecDepth 30000 in
private theorem p460 : Good weight ⟨60,18,39820361,185338977⟩ := move_good p452 60

set_option maxRecDepth 30000 in
private theorem p461 : Good weight ⟨60,19,40360923,207156120⟩ := move_good p453 60

set_option maxRecDepth 30000 in
private theorem p462 : Good weight ⟨60,13,1625470,54922068⟩ := join_good p448 p455

set_option maxRecDepth 30000 in
private theorem p463 : Good weight ⟨60,14,1737921,85630613⟩ := join_good p449 p456

set_option maxRecDepth 30000 in
private theorem p464 : Good weight ⟨60,15,2020438,112356646⟩ := join_good p450 p457

set_option maxRecDepth 30000 in
private theorem p465 : Good weight ⟨60,16,2258117,138335144⟩ := join_good p451 p458

set_option maxRecDepth 30000 in
private theorem p466 : Good weight ⟨60,17,2808386,162865725⟩ := join_good p452 p459

set_option maxRecDepth 30000 in
private theorem p467 : Good weight ⟨60,18,3348948,185338977⟩ := join_good p453 p460

set_option maxRecDepth 30000 in
private theorem p468 : Good weight ⟨60,19,4143582,207156120⟩ := join_good p454 p461

set_option maxRecDepth 30000 in
private theorem p469 : Good weight ⟨61,13,40643540,56889059⟩ := move_good p321 61

set_option maxRecDepth 30000 in
private theorem p470 : Good weight ⟨61,14,40604436,93901034⟩ := move_good p462 61

set_option maxRecDepth 30000 in
private theorem p471 : Good weight ⟨61,15,40716887,124609579⟩ := move_good p463 61

set_option maxRecDepth 30000 in
private theorem p472 : Good weight ⟨61,16,40999404,151335612⟩ := move_good p464 61

set_option maxRecDepth 30000 in
private theorem p473 : Good weight ⟨61,17,41237083,177314110⟩ := move_good p465 61

set_option maxRecDepth 30000 in
private theorem p474 : Good weight ⟨61,18,41787352,201844691⟩ := move_good p466 61

set_option maxRecDepth 30000 in
private theorem p475 : Good weight ⟨61,19,42327914,224317943⟩ := move_good p467 61

set_option maxRecDepth 30000 in
private theorem p476 : Good weight ⟨61,13,1625470,56889059⟩ := join_good p462 p469

set_option maxRecDepth 30000 in
private theorem p477 : Good weight ⟨61,14,1737921,93901034⟩ := join_good p463 p470

set_option maxRecDepth 30000 in
private theorem p478 : Good weight ⟨61,15,2020438,124609579⟩ := join_good p464 p471

set_option maxRecDepth 30000 in
private theorem p479 : Good weight ⟨61,16,2258117,151335612⟩ := join_good p465 p472

set_option maxRecDepth 30000 in
private theorem p480 : Good weight ⟨61,17,2808386,177314110⟩ := join_good p466 p473

set_option maxRecDepth 30000 in
private theorem p481 : Good weight ⟨61,18,3348948,201844691⟩ := join_good p467 p474

set_option maxRecDepth 30000 in
private theorem p482 : Good weight ⟨61,19,4143582,224317943⟩ := join_good p468 p475

set_option maxRecDepth 30000 in
private theorem p483 : Good weight ⟨62,13,41655928,57901447⟩ := move_good p321 62

set_option maxRecDepth 30000 in
private theorem p484 : Good weight ⟨62,14,41616824,96880413⟩ := move_good p476 62

set_option maxRecDepth 30000 in
private theorem p485 : Good weight ⟨62,15,41729275,133892388⟩ := move_good p477 62

set_option maxRecDepth 30000 in
private theorem p486 : Good weight ⟨62,16,42011792,164600933⟩ := move_good p478 62

set_option maxRecDepth 30000 in
private theorem p487 : Good weight ⟨62,17,42249471,191326966⟩ := move_good p479 62

set_option maxRecDepth 30000 in
private theorem p488 : Good weight ⟨62,18,42799740,217305464⟩ := move_good p480 62

set_option maxRecDepth 30000 in
private theorem p489 : Good weight ⟨62,19,43340302,241836045⟩ := move_good p481 62

set_option maxRecDepth 30000 in
private theorem p490 : Good weight ⟨62,13,1625470,57901447⟩ := join_good p476 p483

set_option maxRecDepth 30000 in
private theorem p491 : Good weight ⟨62,14,1737921,96880413⟩ := join_good p477 p484

set_option maxRecDepth 30000 in
private theorem p492 : Good weight ⟨62,15,2020438,133892388⟩ := join_good p478 p485

set_option maxRecDepth 30000 in
private theorem p493 : Good weight ⟨62,16,2258117,164600933⟩ := join_good p479 p486

set_option maxRecDepth 30000 in
private theorem p494 : Good weight ⟨62,17,2808386,191326966⟩ := join_good p480 p487

set_option maxRecDepth 30000 in
private theorem p495 : Good weight ⟨62,18,3348948,217305464⟩ := join_good p481 p488

set_option maxRecDepth 30000 in
private theorem p496 : Good weight ⟨62,19,4143582,241836045⟩ := join_good p482 p489

set_option maxRecDepth 30000 in
private theorem p497 : Good weight ⟨63,13,43739737,59985256⟩ := move_good p321 63

set_option maxRecDepth 30000 in
private theorem p498 : Good weight ⟨63,14,43700633,99976610⟩ := move_good p490 63

set_option maxRecDepth 30000 in
private theorem p499 : Good weight ⟨63,15,43813084,138955576⟩ := move_good p491 63

set_option maxRecDepth 30000 in
private theorem p500 : Good weight ⟨63,16,44095601,175967551⟩ := move_good p492 63

set_option maxRecDepth 30000 in
private theorem p501 : Good weight ⟨63,17,44333280,206676096⟩ := move_good p493 63

set_option maxRecDepth 30000 in
private theorem p502 : Good weight ⟨63,18,44883549,233402129⟩ := move_good p494 63

set_option maxRecDepth 30000 in
private theorem p503 : Good weight ⟨63,19,45424111,259380627⟩ := move_good p495 63

set_option maxRecDepth 30000 in
private theorem p504 : Good weight ⟨63,13,1625470,59985256⟩ := join_good p490 p497

set_option maxRecDepth 30000 in
private theorem p505 : Good weight ⟨63,14,1737921,99976610⟩ := join_good p491 p498

set_option maxRecDepth 30000 in
private theorem p506 : Good weight ⟨63,15,2020438,138955576⟩ := join_good p492 p499

set_option maxRecDepth 30000 in
private theorem p507 : Good weight ⟨63,16,2258117,175967551⟩ := join_good p493 p500

set_option maxRecDepth 30000 in
private theorem p508 : Good weight ⟨63,17,2808386,206676096⟩ := join_good p494 p501

set_option maxRecDepth 30000 in
private theorem p509 : Good weight ⟨63,18,3348948,233402129⟩ := join_good p495 p502

set_option maxRecDepth 30000 in
private theorem p510 : Good weight ⟨63,19,4143582,259380627⟩ := join_good p496 p503

set_option maxRecDepth 30000 in
private theorem p511 : Good weight ⟨64,13,51679627,67925146⟩ := move_good p321 64

set_option maxRecDepth 30000 in
private theorem p512 : Good weight ⟨64,14,51640523,110000309⟩ := move_good p504 64

set_option maxRecDepth 30000 in
private theorem p513 : Good weight ⟨64,15,51752974,149991663⟩ := move_good p505 64

set_option maxRecDepth 30000 in
private theorem p514 : Good weight ⟨64,16,52035491,188970629⟩ := move_good p506 64

set_option maxRecDepth 30000 in
private theorem p515 : Good weight ⟨64,17,52273170,225982604⟩ := move_good p507 64

set_option maxRecDepth 30000 in
private theorem p516 : Good weight ⟨64,18,52823439,256691149⟩ := move_good p508 64

set_option maxRecDepth 30000 in
private theorem p517 : Good weight ⟨64,19,53364001,283417182⟩ := move_good p509 64

set_option maxRecDepth 30000 in
private theorem p518 : Good weight ⟨64,13,1625470,67925146⟩ := join_good p504 p511

set_option maxRecDepth 30000 in
private theorem p519 : Good weight ⟨64,14,1737921,110000309⟩ := join_good p505 p512

set_option maxRecDepth 30000 in
private theorem p520 : Good weight ⟨64,15,2020438,149991663⟩ := join_good p506 p513

set_option maxRecDepth 30000 in
private theorem p521 : Good weight ⟨64,16,2258117,188970629⟩ := join_good p507 p514

set_option maxRecDepth 30000 in
private theorem p522 : Good weight ⟨64,17,2808386,225982604⟩ := join_good p508 p515

set_option maxRecDepth 30000 in
private theorem p523 : Good weight ⟨64,18,3348948,256691149⟩ := join_good p509 p516

set_option maxRecDepth 30000 in
private theorem p524 : Good weight ⟨64,19,4143582,283417182⟩ := join_good p510 p517

set_option maxRecDepth 30000 in
private theorem p525 : Good weight ⟨65,13,55405898,71651417⟩ := move_good p321 65

set_option maxRecDepth 30000 in
private theorem p526 : Good weight ⟨65,14,55366794,121666470⟩ := move_good p518 65

set_option maxRecDepth 30000 in
private theorem p527 : Good weight ⟨65,15,55479245,163741633⟩ := move_good p519 65

set_option maxRecDepth 30000 in
private theorem p528 : Good weight ⟨65,16,55761762,203732987⟩ := move_good p520 65

set_option maxRecDepth 30000 in
private theorem p529 : Good weight ⟨65,17,55999441,242711953⟩ := move_good p521 65

set_option maxRecDepth 30000 in
private theorem p530 : Good weight ⟨65,18,56549710,279723928⟩ := move_good p522 65

set_option maxRecDepth 30000 in
private theorem p531 : Good weight ⟨65,19,57090272,310432473⟩ := move_good p523 65

set_option maxRecDepth 30000 in
private theorem p532 : Good weight ⟨65,13,1625470,71651417⟩ := join_good p518 p525

set_option maxRecDepth 30000 in
private theorem p533 : Good weight ⟨65,14,1737921,121666470⟩ := join_good p519 p526

set_option maxRecDepth 30000 in
private theorem p534 : Good weight ⟨65,15,2020438,163741633⟩ := join_good p520 p527

set_option maxRecDepth 30000 in
private theorem p535 : Good weight ⟨65,16,2258117,203732987⟩ := join_good p521 p528

set_option maxRecDepth 30000 in
private theorem p536 : Good weight ⟨65,17,2808386,242711953⟩ := join_good p522 p529

set_option maxRecDepth 30000 in
private theorem p537 : Good weight ⟨65,18,3348948,279723928⟩ := join_good p523 p530

set_option maxRecDepth 30000 in
private theorem p538 : Good weight ⟨65,19,4143582,310432473⟩ := join_good p524 p531

set_option maxRecDepth 30000 in
private theorem p539 : Good weight ⟨66,13,62074271,78319790⟩ := move_good p321 66

set_option maxRecDepth 30000 in
private theorem p540 : Good weight ⟨66,14,62035167,132061114⟩ := move_good p532 66

set_option maxRecDepth 30000 in
private theorem p541 : Good weight ⟨66,15,62147618,182076167⟩ := move_good p533 66

set_option maxRecDepth 30000 in
private theorem p542 : Good weight ⟨66,16,62430135,224151330⟩ := move_good p534 66

set_option maxRecDepth 30000 in
private theorem p543 : Good weight ⟨66,17,62667814,264142684⟩ := move_good p535 66

set_option maxRecDepth 30000 in
private theorem p544 : Good weight ⟨66,18,63218083,303121650⟩ := move_good p536 66

set_option maxRecDepth 30000 in
private theorem p545 : Good weight ⟨66,19,63758645,340133625⟩ := move_good p537 66

set_option maxRecDepth 30000 in
private theorem p546 : Good weight ⟨66,13,1625470,78319790⟩ := join_good p532 p539

set_option maxRecDepth 30000 in
private theorem p547 : Good weight ⟨66,14,1737921,132061114⟩ := join_good p533 p540

set_option maxRecDepth 30000 in
private theorem p548 : Good weight ⟨66,15,2020438,182076167⟩ := join_good p534 p541

set_option maxRecDepth 30000 in
private theorem p549 : Good weight ⟨66,16,2258117,224151330⟩ := join_good p535 p542

set_option maxRecDepth 30000 in
private theorem p550 : Good weight ⟨66,17,2808386,264142684⟩ := join_good p536 p543

set_option maxRecDepth 30000 in
private theorem p551 : Good weight ⟨66,18,3348948,303121650⟩ := join_good p537 p544

set_option maxRecDepth 30000 in
private theorem p552 : Good weight ⟨66,19,4143582,340133625⟩ := join_good p538 p545

set_option maxRecDepth 30000 in
private theorem p553 : Good weight ⟨67,13,63479089,79724608⟩ := move_good p321 67

set_option maxRecDepth 30000 in
private theorem p554 : Good weight ⟨67,14,63439985,140134305⟩ := move_good p546 67

set_option maxRecDepth 30000 in
private theorem p555 : Good weight ⟨67,15,63552436,193875629⟩ := move_good p547 67

set_option maxRecDepth 30000 in
private theorem p556 : Good weight ⟨67,16,63834953,243890682⟩ := move_good p548 67

set_option maxRecDepth 30000 in
private theorem p557 : Good weight ⟨67,17,64072632,285965845⟩ := move_good p549 67

set_option maxRecDepth 30000 in
private theorem p558 : Good weight ⟨67,18,64622901,325957199⟩ := move_good p550 67

set_option maxRecDepth 30000 in
private theorem p559 : Good weight ⟨67,19,65163463,364936165⟩ := move_good p551 67

set_option maxRecDepth 30000 in
private theorem p560 : Good weight ⟨67,13,1625470,79724608⟩ := join_good p546 p553

set_option maxRecDepth 30000 in
private theorem p561 : Good weight ⟨67,14,1737921,140134305⟩ := join_good p547 p554

set_option maxRecDepth 30000 in
private theorem p562 : Good weight ⟨67,15,2020438,193875629⟩ := join_good p548 p555

set_option maxRecDepth 30000 in
private theorem p563 : Good weight ⟨67,16,2258117,243890682⟩ := join_good p549 p556

set_option maxRecDepth 30000 in
private theorem p564 : Good weight ⟨67,17,2808386,285965845⟩ := join_good p550 p557

set_option maxRecDepth 30000 in
private theorem p565 : Good weight ⟨67,18,3348948,325957199⟩ := join_good p551 p558

set_option maxRecDepth 30000 in
private theorem p566 : Good weight ⟨67,19,4143582,364936165⟩ := join_good p552 p559

set_option maxRecDepth 30000 in
private theorem p567 : Good weight ⟨68,13,66362086,82607605⟩ := move_good p321 68

set_option maxRecDepth 30000 in
private theorem p568 : Good weight ⟨68,14,66322982,144422120⟩ := move_good p560 68

set_option maxRecDepth 30000 in
private theorem p569 : Good weight ⟨68,15,66435433,204831817⟩ := move_good p561 68

set_option maxRecDepth 30000 in
private theorem p570 : Good weight ⟨68,16,66717950,258573141⟩ := move_good p562 68

set_option maxRecDepth 30000 in
private theorem p571 : Good weight ⟨68,17,66955629,308588194⟩ := move_good p563 68

set_option maxRecDepth 30000 in
private theorem p572 : Good weight ⟨68,18,67505898,350663357⟩ := move_good p564 68

set_option maxRecDepth 30000 in
private theorem p573 : Good weight ⟨68,19,68046460,390654711⟩ := move_good p565 68

set_option maxRecDepth 30000 in
private theorem p574 : Good weight ⟨68,13,1625470,82607605⟩ := join_good p560 p567

set_option maxRecDepth 30000 in
private theorem p575 : Good weight ⟨68,14,1737921,144422120⟩ := join_good p561 p568

set_option maxRecDepth 30000 in
private theorem p576 : Good weight ⟨68,15,2020438,204831817⟩ := join_good p562 p569

set_option maxRecDepth 30000 in
private theorem p577 : Good weight ⟨68,16,2258117,258573141⟩ := join_good p563 p570

set_option maxRecDepth 30000 in
private theorem p578 : Good weight ⟨68,17,2808386,308588194⟩ := join_good p564 p571

set_option maxRecDepth 30000 in
private theorem p579 : Good weight ⟨68,18,3348948,350663357⟩ := join_good p565 p572

set_option maxRecDepth 30000 in
private theorem p580 : Good weight ⟨68,19,4143582,390654711⟩ := join_good p566 p573

set_option maxRecDepth 30000 in
private theorem p581 : Good weight ⟨69,13,70874208,87119727⟩ := move_good p321 69

set_option maxRecDepth 30000 in
private theorem p582 : Good weight ⟨69,14,70835104,151817239⟩ := move_good p574 69

set_option maxRecDepth 30000 in
private theorem p583 : Good weight ⟨69,15,70947555,213631754⟩ := move_good p575 69

set_option maxRecDepth 30000 in
private theorem p584 : Good weight ⟨69,16,71230072,274041451⟩ := move_good p576 69

set_option maxRecDepth 30000 in
private theorem p585 : Good weight ⟨69,17,71467751,327782775⟩ := move_good p577 69

set_option maxRecDepth 30000 in
private theorem p586 : Good weight ⟨69,18,72018020,377797828⟩ := move_good p578 69

set_option maxRecDepth 30000 in
private theorem p587 : Good weight ⟨69,19,72558582,419872991⟩ := move_good p579 69

set_option maxRecDepth 30000 in
private theorem p588 : Good weight ⟨69,13,1625470,87119727⟩ := join_good p574 p581

set_option maxRecDepth 30000 in
private theorem p589 : Good weight ⟨69,14,1737921,151817239⟩ := join_good p575 p582

set_option maxRecDepth 30000 in
private theorem p590 : Good weight ⟨69,15,2020438,213631754⟩ := join_good p576 p583

set_option maxRecDepth 30000 in
private theorem p591 : Good weight ⟨69,16,2258117,274041451⟩ := join_good p577 p584

set_option maxRecDepth 30000 in
private theorem p592 : Good weight ⟨69,17,2808386,327782775⟩ := join_good p578 p585

set_option maxRecDepth 30000 in
private theorem p593 : Good weight ⟨69,18,3348948,377797828⟩ := join_good p579 p586

set_option maxRecDepth 30000 in
private theorem p594 : Good weight ⟨69,19,4143582,419872991⟩ := join_good p580 p587

set_option maxRecDepth 30000 in
private theorem p595 : Good weight ⟨70,13,77252602,93498121⟩ := move_good p321 70

set_option maxRecDepth 30000 in
private theorem p596 : Good weight ⟨70,14,77213498,162707755⟩ := move_good p588 70

set_option maxRecDepth 30000 in
private theorem p597 : Good weight ⟨70,15,77325949,227405267⟩ := move_good p589 70

set_option maxRecDepth 30000 in
private theorem p598 : Good weight ⟨70,16,77608466,289219782⟩ := move_good p590 70

set_option maxRecDepth 30000 in
private theorem p599 : Good weight ⟨70,17,77846145,349629479⟩ := move_good p591 70

set_option maxRecDepth 30000 in
private theorem p600 : Good weight ⟨70,18,78396414,403370803⟩ := move_good p592 70

set_option maxRecDepth 30000 in
private theorem p601 : Good weight ⟨70,19,78936976,453385856⟩ := move_good p593 70

set_option maxRecDepth 30000 in
private theorem p602 : Good weight ⟨70,13,1625470,93498121⟩ := join_good p588 p595

set_option maxRecDepth 30000 in
private theorem p603 : Good weight ⟨70,14,1737921,162707755⟩ := join_good p589 p596

set_option maxRecDepth 30000 in
private theorem p604 : Good weight ⟨70,15,2020438,227405267⟩ := join_good p590 p597

set_option maxRecDepth 30000 in
private theorem p605 : Good weight ⟨70,16,2258117,289219782⟩ := join_good p591 p598

set_option maxRecDepth 30000 in
private theorem p606 : Good weight ⟨70,17,2808386,349629479⟩ := join_good p592 p599

set_option maxRecDepth 30000 in
private theorem p607 : Good weight ⟨70,18,3348948,403370803⟩ := join_good p593 p600

set_option maxRecDepth 30000 in
private theorem p608 : Good weight ⟨70,19,4143582,453385856⟩ := join_good p594 p601

set_option maxRecDepth 30000 in
private theorem p609 : Good weight ⟨71,13,82318235,98563754⟩ := move_good p321 71

set_option maxRecDepth 30000 in
private theorem p610 : Good weight ⟨71,14,82279131,174151782⟩ := move_good p602 71

set_option maxRecDepth 30000 in
private theorem p611 : Good weight ⟨71,15,82391582,243361416⟩ := move_good p603 71

set_option maxRecDepth 30000 in
private theorem p612 : Good weight ⟨71,16,82674099,308058928⟩ := move_good p604 71

set_option maxRecDepth 30000 in
private theorem p613 : Good weight ⟨71,17,82911778,369873443⟩ := move_good p605 71

set_option maxRecDepth 30000 in
private theorem p614 : Good weight ⟨71,18,83462047,430283140⟩ := move_good p606 71

set_option maxRecDepth 30000 in
private theorem p615 : Good weight ⟨71,19,84002609,484024464⟩ := move_good p607 71

set_option maxRecDepth 30000 in
private theorem p616 : Good weight ⟨71,13,1625470,98563754⟩ := join_good p602 p609

set_option maxRecDepth 30000 in
private theorem p617 : Good weight ⟨71,14,1737921,174151782⟩ := join_good p603 p610

set_option maxRecDepth 30000 in
private theorem p618 : Good weight ⟨71,15,2020438,243361416⟩ := join_good p604 p611

set_option maxRecDepth 30000 in
private theorem p619 : Good weight ⟨71,16,2258117,308058928⟩ := join_good p605 p612

set_option maxRecDepth 30000 in
private theorem p620 : Good weight ⟨71,17,2808386,369873443⟩ := join_good p606 p613

set_option maxRecDepth 30000 in
private theorem p621 : Good weight ⟨71,18,3348948,430283140⟩ := join_good p607 p614

set_option maxRecDepth 30000 in
private theorem p622 : Good weight ⟨71,19,4143582,484024464⟩ := join_good p608 p615

set_option maxRecDepth 30000 in
private theorem p623 : Good weight ⟨72,13,87634311,103879830⟩ := move_good p321 72

set_option maxRecDepth 30000 in
private theorem p624 : Good weight ⟨72,14,87595207,184533491⟩ := move_good p616 72

set_option maxRecDepth 30000 in
private theorem p625 : Good weight ⟨72,15,87707658,260121519⟩ := move_good p617 72

set_option maxRecDepth 30000 in
private theorem p626 : Good weight ⟨72,16,87990175,329331153⟩ := move_good p618 72

set_option maxRecDepth 30000 in
private theorem p627 : Good weight ⟨72,17,88227854,394028665⟩ := move_good p619 72

set_option maxRecDepth 30000 in
private theorem p628 : Good weight ⟨72,18,88778123,455843180⟩ := move_good p620 72

set_option maxRecDepth 30000 in
private theorem p629 : Good weight ⟨72,19,89318685,516252877⟩ := move_good p621 72

set_option maxRecDepth 30000 in
private theorem p630 : Good weight ⟨72,13,1625470,103879830⟩ := join_good p616 p623

set_option maxRecDepth 30000 in
private theorem p631 : Good weight ⟨72,14,1737921,184533491⟩ := join_good p617 p624

set_option maxRecDepth 30000 in
private theorem p632 : Good weight ⟨72,15,2020438,260121519⟩ := join_good p618 p625

set_option maxRecDepth 30000 in
private theorem p633 : Good weight ⟨72,16,2258117,329331153⟩ := join_good p619 p626

set_option maxRecDepth 30000 in
private theorem p634 : Good weight ⟨72,17,2808386,394028665⟩ := join_good p620 p627

set_option maxRecDepth 30000 in
private theorem p635 : Good weight ⟨72,18,3348948,455843180⟩ := join_good p621 p628

set_option maxRecDepth 30000 in
private theorem p636 : Good weight ⟨72,19,4143582,516252877⟩ := join_good p622 p629

set_option maxRecDepth 30000 in
private theorem p637 : Good weight ⟨73,13,91321502,107567021⟩ := move_good p321 73

set_option maxRecDepth 30000 in
private theorem p638 : Good weight ⟨73,14,91282398,193536758⟩ := move_good p630 73

set_option maxRecDepth 30000 in
private theorem p639 : Good weight ⟨73,15,91394849,274190419⟩ := move_good p631 73

set_option maxRecDepth 30000 in
private theorem p640 : Good weight ⟨73,16,91677366,349778447⟩ := move_good p632 73

set_option maxRecDepth 30000 in
private theorem p641 : Good weight ⟨73,17,91915045,418988081⟩ := move_good p633 73

set_option maxRecDepth 30000 in
private theorem p642 : Good weight ⟨73,18,92465314,483685593⟩ := move_good p634 73

set_option maxRecDepth 30000 in
private theorem p643 : Good weight ⟨73,19,93005876,545500108⟩ := move_good p635 73

set_option maxRecDepth 30000 in
private theorem p644 : Good weight ⟨73,13,1625470,107567021⟩ := join_good p630 p637

set_option maxRecDepth 30000 in
private theorem p645 : Good weight ⟨73,14,1737921,193536758⟩ := join_good p631 p638

set_option maxRecDepth 30000 in
private theorem p646 : Good weight ⟨73,15,2020438,274190419⟩ := join_good p632 p639

set_option maxRecDepth 30000 in
private theorem p647 : Good weight ⟨73,16,2258117,349778447⟩ := join_good p633 p640

set_option maxRecDepth 30000 in
private theorem p648 : Good weight ⟨73,17,2808386,418988081⟩ := join_good p634 p641

set_option maxRecDepth 30000 in
private theorem p649 : Good weight ⟨73,18,3348948,483685593⟩ := join_good p635 p642

set_option maxRecDepth 30000 in
private theorem p650 : Good weight ⟨73,19,4143582,545500108⟩ := join_good p636 p643

set_option maxRecDepth 30000 in
private theorem p651 : Good weight ⟨74,13,97073095,113318614⟩ := move_good p321 74

set_option maxRecDepth 30000 in
private theorem p652 : Good weight ⟨74,14,97033991,202975542⟩ := move_good p644 74

set_option maxRecDepth 30000 in
private theorem p653 : Good weight ⟨74,15,97146442,288945279⟩ := move_good p645 74

set_option maxRecDepth 30000 in
private theorem p654 : Good weight ⟨74,16,97428959,369598940⟩ := move_good p646 74

set_option maxRecDepth 30000 in
private theorem p655 : Good weight ⟨74,17,97666638,445186968⟩ := move_good p647 74

set_option maxRecDepth 30000 in
private theorem p656 : Good weight ⟨74,18,98216907,514396602⟩ := move_good p648 74

set_option maxRecDepth 30000 in
private theorem p657 : Good weight ⟨74,19,98757469,579094114⟩ := move_good p649 74

set_option maxRecDepth 30000 in
private theorem p658 : Good weight ⟨74,13,1625470,113318614⟩ := join_good p644 p651

set_option maxRecDepth 30000 in
private theorem p659 : Good weight ⟨74,14,1737921,202975542⟩ := join_good p645 p652

set_option maxRecDepth 30000 in
private theorem p660 : Good weight ⟨74,15,2020438,288945279⟩ := join_good p646 p653

set_option maxRecDepth 30000 in
private theorem p661 : Good weight ⟨74,16,2258117,369598940⟩ := join_good p647 p654

set_option maxRecDepth 30000 in
private theorem p662 : Good weight ⟨74,17,2808386,445186968⟩ := join_good p648 p655

set_option maxRecDepth 30000 in
private theorem p663 : Good weight ⟨74,18,3348948,514396602⟩ := join_good p649 p656

set_option maxRecDepth 30000 in
private theorem p664 : Good weight ⟨74,19,4143582,579094114⟩ := join_good p650 p657

set_option maxRecDepth 30000 in
private theorem p665 : Good weight ⟨75,13,105167061,121412580⟩ := move_good p321 75

set_option maxRecDepth 30000 in
private theorem p666 : Good weight ⟨75,14,105127957,216821101⟩ := move_good p658 75

set_option maxRecDepth 30000 in
private theorem p667 : Good weight ⟨75,15,105240408,306478029⟩ := move_good p659 75

set_option maxRecDepth 30000 in
private theorem p668 : Good weight ⟨75,16,105522925,392447766⟩ := move_good p660 75

set_option maxRecDepth 30000 in
private theorem p669 : Good weight ⟨75,17,105760604,473101427⟩ := move_good p661 75

set_option maxRecDepth 30000 in
private theorem p670 : Good weight ⟨75,18,106310873,548689455⟩ := move_good p662 75

set_option maxRecDepth 30000 in
private theorem p671 : Good weight ⟨75,19,106851435,617899089⟩ := move_good p663 75

set_option maxRecDepth 30000 in
private theorem p672 : Good weight ⟨75,13,1625470,121412580⟩ := join_good p658 p665

set_option maxRecDepth 30000 in
private theorem p673 : Good weight ⟨75,14,1737921,216821101⟩ := join_good p659 p666

set_option maxRecDepth 30000 in
private theorem p674 : Good weight ⟨75,15,2020438,306478029⟩ := join_good p660 p667

set_option maxRecDepth 30000 in
private theorem p675 : Good weight ⟨75,16,2258117,392447766⟩ := join_good p661 p668

set_option maxRecDepth 30000 in
private theorem p676 : Good weight ⟨75,17,2808386,473101427⟩ := join_good p662 p669

set_option maxRecDepth 30000 in
private theorem p677 : Good weight ⟨75,18,3348948,548689455⟩ := join_good p663 p670

set_option maxRecDepth 30000 in
private theorem p678 : Good weight ⟨75,19,4143582,617899089⟩ := join_good p664 p671

set_option maxRecDepth 30000 in
private theorem p679 : Good weight ⟨76,13,109401914,125647433⟩ := move_good p321 76

set_option maxRecDepth 30000 in
private theorem p680 : Good weight ⟨76,14,109362810,229149920⟩ := move_good p672 76

set_option maxRecDepth 30000 in
private theorem p681 : Good weight ⟨76,15,109475261,324558441⟩ := move_good p673 76

set_option maxRecDepth 30000 in
private theorem p682 : Good weight ⟨76,16,109757778,414215369⟩ := move_good p674 76

set_option maxRecDepth 30000 in
private theorem p683 : Good weight ⟨76,17,109995457,500185106⟩ := move_good p675 76

set_option maxRecDepth 30000 in
private theorem p684 : Good weight ⟨76,18,110545726,580838767⟩ := move_good p676 76

set_option maxRecDepth 30000 in
private theorem p685 : Good weight ⟨76,19,111086288,656426795⟩ := move_good p677 76

set_option maxRecDepth 30000 in
private theorem p686 : Good weight ⟨76,13,1625470,125647433⟩ := join_good p672 p679

set_option maxRecDepth 30000 in
private theorem p687 : Good weight ⟨76,14,1737921,229149920⟩ := join_good p673 p680

set_option maxRecDepth 30000 in
private theorem p688 : Good weight ⟨76,15,2020438,324558441⟩ := join_good p674 p681

set_option maxRecDepth 30000 in
private theorem p689 : Good weight ⟨76,16,2258117,414215369⟩ := join_good p675 p682

set_option maxRecDepth 30000 in
private theorem p690 : Good weight ⟨76,17,2808386,500185106⟩ := join_good p676 p683

set_option maxRecDepth 30000 in
private theorem p691 : Good weight ⟨76,18,3348948,580838767⟩ := join_good p677 p684

set_option maxRecDepth 30000 in
private theorem p692 : Good weight ⟨76,19,4143582,656426795⟩ := join_good p678 p685

set_option maxRecDepth 30000 in
private theorem p693 : Good weight ⟨77,13,118260128,134505647⟩ := move_good p321 77

set_option maxRecDepth 30000 in
private theorem p694 : Good weight ⟨77,14,118221024,242242987⟩ := move_good p686 77

set_option maxRecDepth 30000 in
private theorem p695 : Good weight ⟨77,15,118333475,345745474⟩ := move_good p687 77

set_option maxRecDepth 30000 in
private theorem p696 : Good weight ⟨77,16,118615992,441153995⟩ := move_good p688 77

set_option maxRecDepth 30000 in
private theorem p697 : Good weight ⟨77,17,118853671,530810923⟩ := move_good p689 77

set_option maxRecDepth 30000 in
private theorem p698 : Good weight ⟨77,18,119403940,616780660⟩ := move_good p690 77

set_option maxRecDepth 30000 in
private theorem p699 : Good weight ⟨77,19,119944502,697434321⟩ := move_good p691 77

set_option maxRecDepth 30000 in
private theorem p700 : Good weight ⟨77,13,1625470,134505647⟩ := join_good p686 p693

set_option maxRecDepth 30000 in
private theorem p701 : Good weight ⟨77,14,1737921,242242987⟩ := join_good p687 p694

set_option maxRecDepth 30000 in
private theorem p702 : Good weight ⟨77,15,2020438,345745474⟩ := join_good p688 p695

set_option maxRecDepth 30000 in
private theorem p703 : Good weight ⟨77,16,2258117,441153995⟩ := join_good p689 p696

set_option maxRecDepth 30000 in
private theorem p704 : Good weight ⟨77,17,2808386,530810923⟩ := join_good p690 p697

set_option maxRecDepth 30000 in
private theorem p705 : Good weight ⟨77,18,3348948,616780660⟩ := join_good p691 p698

set_option maxRecDepth 30000 in
private theorem p706 : Good weight ⟨77,19,4143582,697434321⟩ := join_good p692 p699

set_option maxRecDepth 30000 in
private theorem p707 : Good weight ⟨78,13,130088177,146333696⟩ := move_good p321 78

set_option maxRecDepth 30000 in
private theorem p708 : Good weight ⟨78,14,130049073,262929250⟩ := move_good p700 78

set_option maxRecDepth 30000 in
private theorem p709 : Good weight ⟨78,15,130161524,370666590⟩ := move_good p701 78

set_option maxRecDepth 30000 in
private theorem p710 : Good weight ⟨78,16,130444041,474169077⟩ := move_good p702 78

set_option maxRecDepth 30000 in
private theorem p711 : Good weight ⟨78,17,130681720,569577598⟩ := move_good p703 78

set_option maxRecDepth 30000 in
private theorem p712 : Good weight ⟨78,18,131231989,659234526⟩ := move_good p704 78

set_option maxRecDepth 30000 in
private theorem p713 : Good weight ⟨78,19,131772551,745204263⟩ := move_good p705 78

set_option maxRecDepth 30000 in
private theorem p714 : Good weight ⟨78,13,1625470,146333696⟩ := join_good p700 p707

set_option maxRecDepth 30000 in
private theorem p715 : Good weight ⟨78,14,1737921,262929250⟩ := join_good p701 p708

set_option maxRecDepth 30000 in
private theorem p716 : Good weight ⟨78,15,2020438,370666590⟩ := join_good p702 p709

set_option maxRecDepth 30000 in
private theorem p717 : Good weight ⟨78,16,2258117,474169077⟩ := join_good p703 p710

set_option maxRecDepth 30000 in
private theorem p718 : Good weight ⟨78,17,2808386,569577598⟩ := join_good p704 p711

set_option maxRecDepth 30000 in
private theorem p719 : Good weight ⟨78,18,3348948,659234526⟩ := join_good p705 p712

set_option maxRecDepth 30000 in
private theorem p720 : Good weight ⟨78,19,4143582,745204263⟩ := join_good p706 p713

set_option maxRecDepth 30000 in
private theorem p721 : Good weight ⟨79,13,132557791,148803310⟩ := move_good p321 79

set_option maxRecDepth 30000 in
private theorem p722 : Good weight ⟨79,14,132518687,277226913⟩ := move_good p714 79

set_option maxRecDepth 30000 in
private theorem p723 : Good weight ⟨79,15,132631138,393822467⟩ := move_good p715 79

set_option maxRecDepth 30000 in
private theorem p724 : Good weight ⟨79,16,132913655,501559807⟩ := move_good p716 79

set_option maxRecDepth 30000 in
private theorem p725 : Good weight ⟨79,17,133151334,605062294⟩ := move_good p717 79

set_option maxRecDepth 30000 in
private theorem p726 : Good weight ⟨79,18,133701603,700470815⟩ := move_good p718 79

set_option maxRecDepth 30000 in
private theorem p727 : Good weight ⟨79,19,134242165,790127743⟩ := move_good p719 79

set_option maxRecDepth 30000 in
private theorem p728 : Good weight ⟨79,13,1625470,148803310⟩ := join_good p714 p721

set_option maxRecDepth 30000 in
private theorem p729 : Good weight ⟨79,14,1737921,277226913⟩ := join_good p715 p722

set_option maxRecDepth 30000 in
private theorem p730 : Good weight ⟨79,15,2020438,393822467⟩ := join_good p716 p723

set_option maxRecDepth 30000 in
private theorem p731 : Good weight ⟨79,16,2258117,501559807⟩ := join_good p717 p724

set_option maxRecDepth 30000 in
private theorem p732 : Good weight ⟨79,17,2808386,605062294⟩ := join_good p718 p725

set_option maxRecDepth 30000 in
private theorem p733 : Good weight ⟨79,18,3348948,700470815⟩ := join_good p719 p726

set_option maxRecDepth 30000 in
private theorem p734 : Good weight ⟨79,19,4143582,790127743⟩ := join_good p720 p727

set_option maxRecDepth 30000 in
private theorem p735 : Good weight ⟨80,13,145444362,161689881⟩ := move_good p321 80

set_option maxRecDepth 30000 in
private theorem p736 : Good weight ⟨80,14,145405258,292583098⟩ := move_good p728 80

set_option maxRecDepth 30000 in
private theorem p737 : Good weight ⟨80,15,145517709,421006701⟩ := move_good p729 80

set_option maxRecDepth 30000 in
private theorem p738 : Good weight ⟨80,16,145800226,537602255⟩ := move_good p730 80

set_option maxRecDepth 30000 in
private theorem p739 : Good weight ⟨80,17,146037905,645339595⟩ := move_good p731 80

set_option maxRecDepth 30000 in
private theorem p740 : Good weight ⟨80,18,146588174,748842082⟩ := move_good p732 80

set_option maxRecDepth 30000 in
private theorem p741 : Good weight ⟨80,19,147128736,844250603⟩ := move_good p733 80

set_option maxRecDepth 30000 in
private theorem p742 : Good weight ⟨80,13,1625470,161689881⟩ := join_good p728 p735

set_option maxRecDepth 30000 in
private theorem p743 : Good weight ⟨80,14,1737921,292583098⟩ := join_good p729 p736

set_option maxRecDepth 30000 in
private theorem p744 : Good weight ⟨80,15,2020438,421006701⟩ := join_good p730 p737

set_option maxRecDepth 30000 in
private theorem p745 : Good weight ⟨80,16,2258117,537602255⟩ := join_good p731 p738

set_option maxRecDepth 30000 in
private theorem p746 : Good weight ⟨80,17,2808386,645339595⟩ := join_good p732 p739

set_option maxRecDepth 30000 in
private theorem p747 : Good weight ⟨80,18,3348948,748842082⟩ := join_good p733 p740

set_option maxRecDepth 30000 in
private theorem p748 : Good weight ⟨80,19,4143582,844250603⟩ := join_good p734 p741

set_option maxRecDepth 30000 in
private theorem p749 : Good weight ⟨81,13,148131762,164377281⟩ := move_good p321 81

set_option maxRecDepth 30000 in
private theorem p750 : Good weight ⟨81,14,148092658,308157069⟩ := move_good p742 81

set_option maxRecDepth 30000 in
private theorem p751 : Good weight ⟨81,15,148205109,439050286⟩ := move_good p743 81

set_option maxRecDepth 30000 in
private theorem p752 : Good weight ⟨81,16,148487626,567473889⟩ := move_good p744 81

set_option maxRecDepth 30000 in
private theorem p753 : Good weight ⟨81,17,148725305,684069443⟩ := move_good p745 81

set_option maxRecDepth 30000 in
private theorem p754 : Good weight ⟨81,18,149275574,791806783⟩ := move_good p746 81

set_option maxRecDepth 30000 in
private theorem p755 : Good weight ⟨81,19,149816136,895309270⟩ := move_good p747 81

set_option maxRecDepth 30000 in
private theorem p756 : Good weight ⟨81,13,1625470,164377281⟩ := join_good p742 p749

set_option maxRecDepth 30000 in
private theorem p757 : Good weight ⟨81,14,1737921,308157069⟩ := join_good p743 p750

set_option maxRecDepth 30000 in
private theorem p758 : Good weight ⟨81,15,2020438,439050286⟩ := join_good p744 p751

set_option maxRecDepth 30000 in
private theorem p759 : Good weight ⟨81,16,2258117,567473889⟩ := join_good p745 p752

set_option maxRecDepth 30000 in
private theorem p760 : Good weight ⟨81,17,2808386,684069443⟩ := join_good p746 p753

set_option maxRecDepth 30000 in
private theorem p761 : Good weight ⟨81,18,3348948,791806783⟩ := join_good p747 p754

set_option maxRecDepth 30000 in
private theorem p762 : Good weight ⟨81,19,4143582,895309270⟩ := join_good p748 p755

set_option maxRecDepth 30000 in
private theorem p763 : Good weight ⟨82,13,156420340,172665859⟩ := move_good p321 82

set_option maxRecDepth 30000 in
private theorem p764 : Good weight ⟨82,14,156381236,319133047⟩ := move_good p756 82

set_option maxRecDepth 30000 in
private theorem p765 : Good weight ⟨82,15,156493687,462912835⟩ := move_good p757 82

set_option maxRecDepth 30000 in
private theorem p766 : Good weight ⟨82,16,156776204,593806052⟩ := move_good p758 82

set_option maxRecDepth 30000 in
private theorem p767 : Good weight ⟨82,17,157013883,722229655⟩ := move_good p759 82

set_option maxRecDepth 30000 in
private theorem p768 : Good weight ⟨82,18,157564152,838825209⟩ := move_good p760 82

set_option maxRecDepth 30000 in
private theorem p769 : Good weight ⟨82,19,158104714,946562549⟩ := move_good p761 82

set_option maxRecDepth 30000 in
private theorem p770 : Good weight ⟨82,13,1625470,172665859⟩ := join_good p756 p763

set_option maxRecDepth 30000 in
private theorem p771 : Good weight ⟨82,14,1737921,319133047⟩ := join_good p757 p764

set_option maxRecDepth 30000 in
private theorem p772 : Good weight ⟨82,15,2020438,462912835⟩ := join_good p758 p765

set_option maxRecDepth 30000 in
private theorem p773 : Good weight ⟨82,16,2258117,593806052⟩ := join_good p759 p766

set_option maxRecDepth 30000 in
private theorem p774 : Good weight ⟨82,17,2808386,722229655⟩ := join_good p760 p767

set_option maxRecDepth 30000 in
private theorem p775 : Good weight ⟨82,18,3348948,838825209⟩ := join_good p761 p768

set_option maxRecDepth 30000 in
private theorem p776 : Good weight ⟨82,19,4143582,946562549⟩ := join_good p762 p769

set_option maxRecDepth 30000 in
private theorem p777 : Good weight ⟨83,13,162138199,178383718⟩ := move_good p321 83

set_option maxRecDepth 30000 in
private theorem p778 : Good weight ⟨83,14,162099095,333139484⟩ := move_good p770 83

set_option maxRecDepth 30000 in
private theorem p779 : Good weight ⟨83,15,162211546,479606672⟩ := move_good p771 83

set_option maxRecDepth 30000 in
private theorem p780 : Good weight ⟨83,16,162494063,623386460⟩ := move_good p772 83

set_option maxRecDepth 30000 in
private theorem p781 : Good weight ⟨83,17,162731742,754279677⟩ := move_good p773 83

set_option maxRecDepth 30000 in
private theorem p782 : Good weight ⟨83,18,163282011,882703280⟩ := move_good p774 83

set_option maxRecDepth 30000 in
private theorem p783 : Good weight ⟨83,19,163822573,999298834⟩ := move_good p775 83

set_option maxRecDepth 30000 in
private theorem p784 : Good weight ⟨83,13,1625470,178383718⟩ := join_good p770 p777

set_option maxRecDepth 30000 in
private theorem p785 : Good weight ⟨83,14,1737921,333139484⟩ := join_good p771 p778

set_option maxRecDepth 30000 in
private theorem p786 : Good weight ⟨83,15,2020438,479606672⟩ := join_good p772 p779

set_option maxRecDepth 30000 in
private theorem p787 : Good weight ⟨83,16,2258117,623386460⟩ := join_good p773 p780

set_option maxRecDepth 30000 in
private theorem p788 : Good weight ⟨83,17,2808386,754279677⟩ := join_good p774 p781

set_option maxRecDepth 30000 in
private theorem p789 : Good weight ⟨83,18,3348948,882703280⟩ := join_good p775 p782

set_option maxRecDepth 30000 in
private theorem p790 : Good weight ⟨83,19,4143582,999298834⟩ := join_good p776 p783

set_option maxRecDepth 30000 in
private theorem p791 : Good weight ⟨84,13,171010254,187255773⟩ := move_good p321 84

set_option maxRecDepth 30000 in
private theorem p792 : Good weight ⟨84,14,170971150,347729398⟩ := move_good p784 84

set_option maxRecDepth 30000 in
private theorem p793 : Good weight ⟨84,15,171083601,502485164⟩ := move_good p785 84

set_option maxRecDepth 30000 in
private theorem p794 : Good weight ⟨84,16,171366118,648952352⟩ := move_good p786 84

set_option maxRecDepth 30000 in
private theorem p795 : Good weight ⟨84,17,171603797,792732140⟩ := move_good p787 84

set_option maxRecDepth 30000 in
private theorem p796 : Good weight ⟨84,18,172154066,923625357⟩ := move_good p788 84

set_option maxRecDepth 30000 in
private theorem p797 : Good weight ⟨84,19,172694628,1052048960⟩ := move_good p789 84

set_option maxRecDepth 30000 in
private theorem p798 : Good weight ⟨84,13,1625470,187255773⟩ := join_good p784 p791

set_option maxRecDepth 30000 in
private theorem p799 : Good weight ⟨84,14,1737921,347729398⟩ := join_good p785 p792

set_option maxRecDepth 30000 in
private theorem p800 : Good weight ⟨84,15,2020438,502485164⟩ := join_good p786 p793

set_option maxRecDepth 30000 in
private theorem p801 : Good weight ⟨84,16,2258117,648952352⟩ := join_good p787 p794

set_option maxRecDepth 30000 in
private theorem p802 : Good weight ⟨84,17,2808386,792732140⟩ := join_good p788 p795

set_option maxRecDepth 30000 in
private theorem p803 : Good weight ⟨84,18,3348948,923625357⟩ := join_good p789 p796

set_option maxRecDepth 30000 in
private theorem p804 : Good weight ⟨84,19,4143582,1052048960⟩ := join_good p790 p797

set_option maxRecDepth 30000 in
private theorem p805 : Good weight ⟨85,13,183405844,199651363⟩ := move_good p321 85

set_option maxRecDepth 30000 in
private theorem p806 : Good weight ⟨85,14,183366740,368997043⟩ := move_good p798 85

set_option maxRecDepth 30000 in
private theorem p807 : Good weight ⟨85,15,183479191,529470668⟩ := move_good p799 85

set_option maxRecDepth 30000 in
private theorem p808 : Good weight ⟨85,16,183761708,684226434⟩ := move_good p800 85

set_option maxRecDepth 30000 in
private theorem p809 : Good weight ⟨85,17,183999387,830693622⟩ := move_good p801 85

set_option maxRecDepth 30000 in
private theorem p810 : Good weight ⟨85,18,184549656,974473410⟩ := move_good p802 85

set_option maxRecDepth 30000 in
private theorem p811 : Good weight ⟨85,19,185090218,1105366627⟩ := move_good p803 85

set_option maxRecDepth 30000 in
private theorem p812 : Good weight ⟨85,13,1625470,199651363⟩ := join_good p798 p805

set_option maxRecDepth 30000 in
private theorem p813 : Good weight ⟨85,14,1737921,368997043⟩ := join_good p799 p806

set_option maxRecDepth 30000 in
private theorem p814 : Good weight ⟨85,15,2020438,529470668⟩ := join_good p800 p807

set_option maxRecDepth 30000 in
private theorem p815 : Good weight ⟨85,16,2258117,684226434⟩ := join_good p801 p808

set_option maxRecDepth 30000 in
private theorem p816 : Good weight ⟨85,17,2808386,830693622⟩ := join_good p802 p809

set_option maxRecDepth 30000 in
private theorem p817 : Good weight ⟨85,18,3348948,974473410⟩ := join_good p803 p810

set_option maxRecDepth 30000 in
private theorem p818 : Good weight ⟨85,19,4143582,1105366627⟩ := join_good p804 p811

set_option maxRecDepth 30000 in
private theorem p819 : Good weight ⟨86,13,189852805,206098324⟩ := move_good p321 86

set_option maxRecDepth 30000 in
private theorem p820 : Good weight ⟨86,14,189813701,387839594⟩ := move_good p812 86

set_option maxRecDepth 30000 in
private theorem p821 : Good weight ⟨86,15,189926152,557185274⟩ := move_good p813 86

set_option maxRecDepth 30000 in
private theorem p822 : Good weight ⟨86,16,190208669,717658899⟩ := move_good p814 86

set_option maxRecDepth 30000 in
private theorem p823 : Good weight ⟨86,17,190446348,872414665⟩ := move_good p815 86

set_option maxRecDepth 30000 in
private theorem p824 : Good weight ⟨86,18,190996617,1018881853⟩ := move_good p816 86

set_option maxRecDepth 30000 in
private theorem p825 : Good weight ⟨86,19,191537179,1162661641⟩ := move_good p817 86

set_option maxRecDepth 30000 in
private theorem p826 : Good weight ⟨86,13,1625470,206098324⟩ := join_good p812 p819

set_option maxRecDepth 30000 in
private theorem p827 : Good weight ⟨86,14,1737921,387839594⟩ := join_good p813 p820

set_option maxRecDepth 30000 in
private theorem p828 : Good weight ⟨86,15,2020438,557185274⟩ := join_good p814 p821

set_option maxRecDepth 30000 in
private theorem p829 : Good weight ⟨86,16,2258117,717658899⟩ := join_good p815 p822

set_option maxRecDepth 30000 in
private theorem p830 : Good weight ⟨86,17,2808386,872414665⟩ := join_good p816 p823

set_option maxRecDepth 30000 in
private theorem p831 : Good weight ⟨86,18,3348948,1018881853⟩ := join_good p817 p824

set_option maxRecDepth 30000 in
private theorem p832 : Good weight ⟨86,19,4143582,1162661641⟩ := join_good p818 p825

set_option maxRecDepth 30000 in
private theorem p833 : Good weight ⟨87,13,193139858,209385377⟩ := move_good p321 87

set_option maxRecDepth 30000 in
private theorem p834 : Good weight ⟨87,14,193100754,397573608⟩ := move_good p826 87

set_option maxRecDepth 30000 in
private theorem p835 : Good weight ⟨87,15,193213205,579314878⟩ := move_good p827 87

set_option maxRecDepth 30000 in
private theorem p836 : Good weight ⟨87,16,193495722,748660558⟩ := move_good p828 87

set_option maxRecDepth 30000 in
private theorem p837 : Good weight ⟨87,17,193733401,909134183⟩ := move_good p829 87

set_option maxRecDepth 30000 in
private theorem p838 : Good weight ⟨87,18,194283670,1063889949⟩ := move_good p830 87

set_option maxRecDepth 30000 in
private theorem p839 : Good weight ⟨87,19,194824232,1210357137⟩ := move_good p831 87

set_option maxRecDepth 30000 in
private theorem p840 : Good weight ⟨87,13,1625470,209385377⟩ := join_good p826 p833

set_option maxRecDepth 30000 in
private theorem p841 : Good weight ⟨87,14,1737921,397573608⟩ := join_good p827 p834

set_option maxRecDepth 30000 in
private theorem p842 : Good weight ⟨87,15,2020438,579314878⟩ := join_good p828 p835

set_option maxRecDepth 30000 in
private theorem p843 : Good weight ⟨87,16,2258117,748660558⟩ := join_good p829 p836

set_option maxRecDepth 30000 in
private theorem p844 : Good weight ⟨87,17,2808386,909134183⟩ := join_good p830 p837

set_option maxRecDepth 30000 in
private theorem p845 : Good weight ⟨87,18,3348948,1063889949⟩ := join_good p831 p838

set_option maxRecDepth 30000 in
private theorem p846 : Good weight ⟨87,19,4143582,1210357137⟩ := join_good p832 p839

set_option maxRecDepth 30000 in
private theorem p847 : Good weight ⟨88,13,199842957,216088476⟩ := move_good p321 88

set_option maxRecDepth 30000 in
private theorem p848 : Good weight ⟨88,14,199803853,407563760⟩ := move_good p840 88

set_option maxRecDepth 30000 in
private theorem p849 : Good weight ⟨88,15,199916304,595751991⟩ := move_good p841 88

set_option maxRecDepth 30000 in
private theorem p850 : Good weight ⟨88,16,200198821,777493261⟩ := move_good p842 88

set_option maxRecDepth 30000 in
private theorem p851 : Good weight ⟨88,17,200436500,946838941⟩ := move_good p843 88

set_option maxRecDepth 30000 in
private theorem p852 : Good weight ⟨88,18,200986769,1107312566⟩ := move_good p844 88

set_option maxRecDepth 30000 in
private theorem p853 : Good weight ⟨88,19,201527331,1262068332⟩ := move_good p845 88

set_option maxRecDepth 30000 in
private theorem p854 : Good weight ⟨88,13,1625470,216088476⟩ := join_good p840 p847

set_option maxRecDepth 30000 in
private theorem p855 : Good weight ⟨88,14,1737921,407563760⟩ := join_good p841 p848

set_option maxRecDepth 30000 in
private theorem p856 : Good weight ⟨88,15,2020438,595751991⟩ := join_good p842 p849

set_option maxRecDepth 30000 in
private theorem p857 : Good weight ⟨88,16,2258117,777493261⟩ := join_good p843 p850

set_option maxRecDepth 30000 in
private theorem p858 : Good weight ⟨88,17,2808386,946838941⟩ := join_good p844 p851

set_option maxRecDepth 30000 in
private theorem p859 : Good weight ⟨88,18,3348948,1107312566⟩ := join_good p845 p852

set_option maxRecDepth 30000 in
private theorem p860 : Good weight ⟨88,19,4143582,1262068332⟩ := join_good p846 p853

set_option maxRecDepth 30000 in
private theorem p861 : Good weight ⟨89,14,220972022,435435028⟩ := move_good p854 89

set_option maxRecDepth 30000 in
private theorem p862 : Good weight ⟨89,15,221084473,626910312⟩ := move_good p855 89

set_option maxRecDepth 30000 in
private theorem p863 : Good weight ⟨89,16,221366990,815098543⟩ := move_good p856 89

set_option maxRecDepth 30000 in
private theorem p864 : Good weight ⟨89,17,221604669,996839813⟩ := move_good p857 89

set_option maxRecDepth 30000 in
private theorem p865 : Good weight ⟨89,18,222154938,1166185493⟩ := move_good p858 89

set_option maxRecDepth 30000 in
private theorem p866 : Good weight ⟨89,19,222695500,1326659118⟩ := move_good p859 89

set_option maxRecDepth 30000 in
private theorem p867 : Good weight ⟨89,14,1737921,435435028⟩ := join_good p855 p861

set_option maxRecDepth 30000 in
private theorem p868 : Good weight ⟨89,15,2020438,626910312⟩ := join_good p856 p862

set_option maxRecDepth 30000 in
private theorem p869 : Good weight ⟨89,16,2258117,815098543⟩ := join_good p857 p863

set_option maxRecDepth 30000 in
private theorem p870 : Good weight ⟨89,17,2808386,996839813⟩ := join_good p858 p864

set_option maxRecDepth 30000 in
private theorem p871 : Good weight ⟨89,18,3348948,1166185493⟩ := join_good p859 p865

set_option maxRecDepth 30000 in
private theorem p872 : Good weight ⟨89,19,4143582,1326659118⟩ := join_good p860 p866

set_option maxRecDepth 30000 in
private theorem p873 : Good weight ⟨90,14,235996864,450459870⟩ := move_good p854 90

set_option maxRecDepth 30000 in
private theorem p874 : Good weight ⟨90,15,236109315,669806422⟩ := move_good p867 90

set_option maxRecDepth 30000 in
private theorem p875 : Good weight ⟨90,16,236391832,861281706⟩ := move_good p868 90

set_option maxRecDepth 30000 in
private theorem p876 : Good weight ⟨90,17,236629511,1049469937⟩ := move_good p869 90

set_option maxRecDepth 30000 in
private theorem p877 : Good weight ⟨90,18,237179780,1231211207⟩ := move_good p870 90

set_option maxRecDepth 30000 in
private theorem p878 : Good weight ⟨90,19,237720342,1400556887⟩ := move_good p871 90

set_option maxRecDepth 30000 in
private theorem p879 : Good weight ⟨90,14,1737921,450459870⟩ := join_good p867 p873

set_option maxRecDepth 30000 in
private theorem p880 : Good weight ⟨90,15,2020438,669806422⟩ := join_good p868 p874

set_option maxRecDepth 30000 in
private theorem p881 : Good weight ⟨90,16,2258117,861281706⟩ := join_good p869 p875

set_option maxRecDepth 30000 in
private theorem p882 : Good weight ⟨90,17,2808386,1049469937⟩ := join_good p870 p876

set_option maxRecDepth 30000 in
private theorem p883 : Good weight ⟨90,18,3348948,1231211207⟩ := join_good p871 p877

set_option maxRecDepth 30000 in
private theorem p884 : Good weight ⟨90,19,4143582,1400556887⟩ := join_good p872 p878

set_option maxRecDepth 30000 in
private theorem p885 : Good weight ⟨91,14,243792339,458255345⟩ := move_good p854 91

set_option maxRecDepth 30000 in
private theorem p886 : Good weight ⟨91,15,243904790,692626739⟩ := move_good p879 91

set_option maxRecDepth 30000 in
private theorem p887 : Good weight ⟨91,16,244187307,911973291⟩ := move_good p880 91

set_option maxRecDepth 30000 in
private theorem p888 : Good weight ⟨91,17,244424986,1103448575⟩ := move_good p881 91

set_option maxRecDepth 30000 in
private theorem p889 : Good weight ⟨91,18,244975255,1291636806⟩ := move_good p882 91

set_option maxRecDepth 30000 in
private theorem p890 : Good weight ⟨91,19,245515817,1473378076⟩ := move_good p883 91

set_option maxRecDepth 30000 in
private theorem p891 : Good weight ⟨91,14,1737921,458255345⟩ := join_good p879 p885

set_option maxRecDepth 30000 in
private theorem p892 : Good weight ⟨91,15,2020438,692626739⟩ := join_good p880 p886

set_option maxRecDepth 30000 in
private theorem p893 : Good weight ⟨91,16,2258117,911973291⟩ := join_good p881 p887

set_option maxRecDepth 30000 in
private theorem p894 : Good weight ⟨91,17,2808386,1103448575⟩ := join_good p882 p888

set_option maxRecDepth 30000 in
private theorem p895 : Good weight ⟨91,18,3348948,1291636806⟩ := join_good p883 p889

set_option maxRecDepth 30000 in
private theorem p896 : Good weight ⟨91,19,4143582,1473378076⟩ := join_good p884 p890

set_option maxRecDepth 30000 in
private theorem p897 : Good weight ⟨92,14,259965045,474428051⟩ := move_good p854 92

set_option maxRecDepth 30000 in
private theorem p898 : Good weight ⟨92,15,260077496,716594920⟩ := move_good p891 92

set_option maxRecDepth 30000 in
private theorem p899 : Good weight ⟨92,16,260360013,950966314⟩ := move_good p892 92

set_option maxRecDepth 30000 in
private theorem p900 : Good weight ⟨92,17,260597692,1170312866⟩ := move_good p893 92

set_option maxRecDepth 30000 in
private theorem p901 : Good weight ⟨92,18,261147961,1361788150⟩ := move_good p894 92

set_option maxRecDepth 30000 in
private theorem p902 : Good weight ⟨92,14,1737921,474428051⟩ := join_good p891 p897

set_option maxRecDepth 30000 in
private theorem p903 : Good weight ⟨92,15,2020438,716594920⟩ := join_good p892 p898

set_option maxRecDepth 30000 in
private theorem p904 : Good weight ⟨92,16,2258117,950966314⟩ := join_good p893 p899

set_option maxRecDepth 30000 in
private theorem p905 : Good weight ⟨92,17,2808386,1170312866⟩ := join_good p894 p900

set_option maxRecDepth 30000 in
private theorem p906 : Good weight ⟨92,18,3348948,1361788150⟩ := join_good p895 p901

set_option maxRecDepth 30000 in
private theorem p907 : Good weight ⟨93,14,268348612,482811618⟩ := move_good p854 93

set_option maxRecDepth 30000 in
private theorem p908 : Good weight ⟨93,15,268461063,741151193⟩ := move_good p902 93

set_option maxRecDepth 30000 in
private theorem p909 : Good weight ⟨93,16,268743580,983318062⟩ := move_good p903 93

set_option maxRecDepth 30000 in
private theorem p910 : Good weight ⟨93,17,268981259,1217689456⟩ := move_good p904 93

set_option maxRecDepth 30000 in
private theorem p911 : Good weight ⟨93,18,269531528,1437036008⟩ := move_good p905 93

set_option maxRecDepth 30000 in
private theorem p912 : Good weight ⟨93,14,1737921,482811618⟩ := join_good p902 p907

set_option maxRecDepth 30000 in
private theorem p913 : Good weight ⟨93,15,2020438,741151193⟩ := join_good p903 p908

set_option maxRecDepth 30000 in
private theorem p914 : Good weight ⟨93,16,2258117,983318062⟩ := join_good p904 p909

set_option maxRecDepth 30000 in
private theorem p915 : Good weight ⟨93,17,2808386,1217689456⟩ := join_good p905 p910

set_option maxRecDepth 30000 in
private theorem p916 : Good weight ⟨93,18,3348948,1437036008⟩ := join_good p906 p911

set_option maxRecDepth 30000 in
private theorem p917 : Good weight ⟨94,14,281304489,495767495⟩ := move_good p854 94

set_option maxRecDepth 30000 in
private theorem p918 : Good weight ⟨94,15,281416940,762490637⟩ := move_good p912 94

set_option maxRecDepth 30000 in
private theorem p919 : Good weight ⟨94,16,281699457,1020830212⟩ := move_good p913 94

set_option maxRecDepth 30000 in
private theorem p920 : Good weight ⟨94,17,281937136,1262997081⟩ := move_good p914 94

set_option maxRecDepth 30000 in
private theorem p921 : Good weight ⟨94,14,1737921,495767495⟩ := join_good p912 p917

set_option maxRecDepth 30000 in
private theorem p922 : Good weight ⟨94,15,2020438,762490637⟩ := join_good p913 p918

set_option maxRecDepth 30000 in
private theorem p923 : Good weight ⟨94,16,2258117,1020830212⟩ := join_good p914 p919

set_option maxRecDepth 30000 in
private theorem p924 : Good weight ⟨94,17,2808386,1262997081⟩ := join_good p915 p920

set_option maxRecDepth 30000 in
private theorem p925 : Good weight ⟨95,14,308626372,523089378⟩ := move_good p854 95

set_option maxRecDepth 30000 in
private theorem p926 : Good weight ⟨95,15,308738823,802768397⟩ := move_good p921 95

set_option maxRecDepth 30000 in
private theorem p927 : Good weight ⟨95,16,309021340,1069491539⟩ := move_good p922 95

set_option maxRecDepth 30000 in
private theorem p928 : Good weight ⟨95,17,309259019,1327831114⟩ := move_good p923 95

set_option maxRecDepth 30000 in
private theorem p929 : Good weight ⟨95,14,1737921,523089378⟩ := join_good p921 p925

set_option maxRecDepth 30000 in
private theorem p930 : Good weight ⟨95,15,2020438,802768397⟩ := join_good p922 p926

set_option maxRecDepth 30000 in
private theorem p931 : Good weight ⟨95,16,2258117,1069491539⟩ := join_good p923 p927

set_option maxRecDepth 30000 in
private theorem p932 : Good weight ⟨95,17,2808386,1327831114⟩ := join_good p924 p928

set_option maxRecDepth 30000 in
private theorem p933 : Good weight ⟨96,14,313367611,527830617⟩ := move_good p854 96

set_option maxRecDepth 30000 in
private theorem p934 : Good weight ⟨96,15,313480062,834831519⟩ := move_good p929 96

set_option maxRecDepth 30000 in
private theorem p935 : Good weight ⟨96,16,313762579,1114510538⟩ := move_good p930 96

set_option maxRecDepth 30000 in
private theorem p936 : Good weight ⟨96,17,314000258,1381233680⟩ := move_good p931 96

set_option maxRecDepth 30000 in
private theorem p937 : Good weight ⟨96,14,1737921,527830617⟩ := join_good p929 p933

set_option maxRecDepth 30000 in
private theorem p938 : Good weight ⟨96,15,2020438,834831519⟩ := join_good p930 p934

set_option maxRecDepth 30000 in
private theorem p939 : Good weight ⟨96,16,2258117,1114510538⟩ := join_good p931 p935

set_option maxRecDepth 30000 in
private theorem p940 : Good weight ⟨96,17,2808386,1381233680⟩ := join_good p932 p936

set_option maxRecDepth 30000 in
private theorem p941 : Good weight ⟨97,14,358551169,573014175⟩ := move_good p854 97

set_option maxRecDepth 30000 in
private theorem p942 : Good weight ⟨97,15,358663620,884756316⟩ := move_good p937 97

set_option maxRecDepth 30000 in
private theorem p943 : Good weight ⟨97,16,358946137,1191757218⟩ := move_good p938 97

set_option maxRecDepth 30000 in
private theorem p944 : Good weight ⟨97,17,359183816,1471436237⟩ := move_good p939 97

set_option maxRecDepth 30000 in
private theorem p945 : Good weight ⟨97,14,1737921,573014175⟩ := join_good p937 p941

set_option maxRecDepth 30000 in
private theorem p946 : Good weight ⟨97,15,2020438,884756316⟩ := join_good p938 p942

set_option maxRecDepth 30000 in
private theorem p947 : Good weight ⟨97,16,2258117,1191757218⟩ := join_good p939 p943

set_option maxRecDepth 30000 in
private theorem p948 : Good weight ⟨97,17,2808386,1471436237⟩ := join_good p940 p944

set_option maxRecDepth 30000 in
private theorem p949 : Good weight ⟨98,14,374650577,589113583⟩ := move_good p854 98

set_option maxRecDepth 30000 in
private theorem p950 : Good weight ⟨98,15,374763028,946039282⟩ := move_good p945 98

set_option maxRecDepth 30000 in
private theorem p951 : Good weight ⟨98,16,375045545,1257781423⟩ := move_good p946 98

set_option maxRecDepth 30000 in
private theorem p952 : Good weight ⟨98,14,1737921,589113583⟩ := join_good p945 p949

set_option maxRecDepth 30000 in
private theorem p953 : Good weight ⟨98,15,2020438,946039282⟩ := join_good p946 p950

set_option maxRecDepth 30000 in
private theorem p954 : Good weight ⟨98,16,2258117,1257781423⟩ := join_good p947 p951

set_option maxRecDepth 30000 in
private theorem p955 : Good weight ⟨99,14,402685645,617148651⟩ := move_good p854 99

set_option maxRecDepth 30000 in
private theorem p956 : Good weight ⟨99,15,402798096,990173758⟩ := move_good p952 99

set_option maxRecDepth 30000 in
private theorem p957 : Good weight ⟨99,16,403080613,1347099457⟩ := move_good p953 99

set_option maxRecDepth 30000 in
private theorem p958 : Good weight ⟨99,14,1737921,617148651⟩ := join_good p952 p955

set_option maxRecDepth 30000 in
private theorem p959 : Good weight ⟨99,15,2020438,990173758⟩ := join_good p953 p956

set_option maxRecDepth 30000 in
private theorem p960 : Good weight ⟨99,16,2258117,1347099457⟩ := join_good p954 p957

set_option maxRecDepth 30000 in
private theorem p961 : Good weight ⟨100,14,420247749,634710755⟩ := move_good p854 100

set_option maxRecDepth 30000 in
private theorem p962 : Good weight ⟨100,15,420360200,1035770930⟩ := move_good p958 100

set_option maxRecDepth 30000 in
private theorem p963 : Good weight ⟨100,16,420642717,1408796037⟩ := move_good p959 100

set_option maxRecDepth 30000 in
private theorem p964 : Good weight ⟨100,14,1737921,634710755⟩ := join_good p958 p961

set_option maxRecDepth 30000 in
private theorem p965 : Good weight ⟨100,15,2020438,1035770930⟩ := join_good p959 p962

set_option maxRecDepth 30000 in
private theorem p966 : Good weight ⟨100,16,2258117,1408796037⟩ := join_good p960 p963

set_option maxRecDepth 30000 in
private theorem p967 : Good weight ⟨101,14,438380408,652843414⟩ := move_good p854 101

set_option maxRecDepth 30000 in
private theorem p968 : Good weight ⟨101,15,438492859,1071465693⟩ := move_good p964 101

set_option maxRecDepth 30000 in
private theorem p969 : Good weight ⟨101,16,438775376,1472525868⟩ := move_good p965 101

set_option maxRecDepth 30000 in
private theorem p970 : Good weight ⟨101,14,1737921,652843414⟩ := join_good p964 p967

set_option maxRecDepth 30000 in
private theorem p971 : Good weight ⟨101,15,2020438,1071465693⟩ := join_good p965 p968

set_option maxRecDepth 30000 in
private theorem p972 : Good weight ⟨101,16,2258117,1472525868⟩ := join_good p966 p969

set_option maxRecDepth 30000 in
private theorem p973 : Good weight ⟨102,14,444553527,659016533⟩ := move_good p854 102

set_option maxRecDepth 30000 in
private theorem p974 : Good weight ⟨102,15,444665978,1095771471⟩ := move_good p970 102

set_option maxRecDepth 30000 in
private theorem p975 : Good weight ⟨102,14,1737921,659016533⟩ := join_good p970 p973

set_option maxRecDepth 30000 in
private theorem p976 : Good weight ⟨102,15,2020438,1095771471⟩ := join_good p971 p974

set_option maxRecDepth 30000 in
private theorem p977 : Good weight ⟨103,14,463465966,677928972⟩ := move_good p854 103

set_option maxRecDepth 30000 in
private theorem p978 : Good weight ⟨103,15,463578417,1120857029⟩ := move_good p975 103

set_option maxRecDepth 30000 in
private theorem p979 : Good weight ⟨103,14,1737921,677928972⟩ := join_good p975 p977

set_option maxRecDepth 30000 in
private theorem p980 : Good weight ⟨103,15,2020438,1120857029⟩ := join_good p976 p978

set_option maxRecDepth 30000 in
private theorem p981 : Good weight ⟨104,14,496324619,710787625⟩ := move_good p854 104

set_option maxRecDepth 30000 in
private theorem p982 : Good weight ⟨104,15,496437070,1172628121⟩ := move_good p979 104

set_option maxRecDepth 30000 in
private theorem p983 : Good weight ⟨104,14,1737921,710787625⟩ := join_good p979 p981

set_option maxRecDepth 30000 in
private theorem p984 : Good weight ⟨104,15,2020438,1172628121⟩ := join_good p980 p982

set_option maxRecDepth 30000 in
private theorem p985 : Good weight ⟨105,14,516863050,731326056⟩ := move_good p854 105

set_option maxRecDepth 30000 in
private theorem p986 : Good weight ⟨105,15,516975501,1226025205⟩ := move_good p983 105

set_option maxRecDepth 30000 in
private theorem p987 : Good weight ⟨105,14,1737921,731326056⟩ := join_good p983 p985

set_option maxRecDepth 30000 in
private theorem p988 : Good weight ⟨105,15,2020438,1226025205⟩ := join_good p984 p986

set_option maxRecDepth 30000 in
private theorem p989 : Good weight ⟨106,14,538034460,752497466⟩ := move_good p854 106

set_option maxRecDepth 30000 in
private theorem p990 : Good weight ⟨106,15,538146911,1267735046⟩ := move_good p987 106

set_option maxRecDepth 30000 in
private theorem p991 : Good weight ⟨106,14,1737921,752497466⟩ := join_good p987 p989

set_option maxRecDepth 30000 in
private theorem p992 : Good weight ⟨106,15,2020438,1267735046⟩ := join_good p988 p990

set_option maxRecDepth 30000 in
private theorem p993 : Good weight ⟨107,14,545234480,759697486⟩ := move_good p854 107

set_option maxRecDepth 30000 in
private theorem p994 : Good weight ⟨107,15,545346931,1296106476⟩ := move_good p991 107

set_option maxRecDepth 30000 in
private theorem p995 : Good weight ⟨107,14,1737921,759697486⟩ := join_good p991 p993

set_option maxRecDepth 30000 in
private theorem p996 : Good weight ⟨107,15,2020438,1296106476⟩ := join_good p992 p994

set_option maxRecDepth 30000 in
private theorem p997 : Good weight ⟨108,14,567269910,781732916⟩ := move_good p854 108

set_option maxRecDepth 30000 in
private theorem p998 : Good weight ⟨108,15,567382361,1325341926⟩ := move_good p995 108

set_option maxRecDepth 30000 in
private theorem p999 : Good weight ⟨108,14,1737921,781732916⟩ := join_good p995 p997

set_option maxRecDepth 30000 in
private theorem p1000 : Good weight ⟨108,15,2020438,1325341926⟩ := join_good p996 p998

set_option maxRecDepth 30000 in
private theorem p1001 : Good weight ⟨109,14,589968559,804431565⟩ := move_good p854 109

set_option maxRecDepth 30000 in
private theorem p1002 : Good weight ⟨109,15,590081010,1370076005⟩ := move_good p999 109

set_option maxRecDepth 30000 in
private theorem p1003 : Good weight ⟨109,14,1737921,804431565⟩ := join_good p999 p1001

set_option maxRecDepth 30000 in
private theorem p1004 : Good weight ⟨109,15,2020438,1370076005⟩ := join_good p1000 p1002

set_option maxRecDepth 30000 in
private theorem p1005 : Good weight ⟨110,14,605475948,819938954⟩ := move_good p854 110

set_option maxRecDepth 30000 in
private theorem p1006 : Good weight ⟨110,15,605588399,1408282043⟩ := move_good p1003 110

set_option maxRecDepth 30000 in
private theorem p1007 : Good weight ⟨110,14,1737921,819938954⟩ := join_good p1003 p1005

set_option maxRecDepth 30000 in
private theorem p1008 : Good weight ⟨110,15,2020438,1408282043⟩ := join_good p1004 p1006

set_option maxRecDepth 30000 in
private theorem p1009 : Good weight ⟨111,14,613343603,827806609⟩ := move_good p854 111

set_option maxRecDepth 30000 in
private theorem p1010 : Good weight ⟨111,15,613456054,1431657087⟩ := move_good p1007 111

set_option maxRecDepth 30000 in
private theorem p1011 : Good weight ⟨111,14,1737921,827806609⟩ := join_good p1007 p1009

set_option maxRecDepth 30000 in
private theorem p1012 : Good weight ⟨111,15,2020438,1431657087⟩ := join_good p1008 p1010

set_option maxRecDepth 30000 in
private theorem p1013 : Good weight ⟨112,14,662176228,876639234⟩ := move_good p854 112

set_option maxRecDepth 30000 in
private theorem p1014 : Good weight ⟨112,14,1737921,876639234⟩ := join_good p1011 p1013

set_option maxRecDepth 30000 in
private theorem p1015 : Good weight ⟨113,14,705055454,919518460⟩ := move_good p854 113

set_option maxRecDepth 30000 in
private theorem p1016 : Good weight ⟨113,14,1737921,919518460⟩ := join_good p1014 p1015

set_option maxRecDepth 30000 in
private theorem p1017 : Good weight ⟨114,14,713875785,928338791⟩ := move_good p854 114

set_option maxRecDepth 30000 in
private theorem p1018 : Good weight ⟨114,14,1737921,928338791⟩ := join_good p1016 p1017

set_option maxRecDepth 30000 in
private theorem p1019 : Good weight ⟨115,14,731765032,946228038⟩ := move_good p854 115

set_option maxRecDepth 30000 in
private theorem p1020 : Good weight ⟨115,14,1737921,946228038⟩ := join_good p1018 p1019

set_option maxRecDepth 30000 in
private theorem p1021 : Good weight ⟨116,14,759228117,973691123⟩ := move_good p854 116

set_option maxRecDepth 30000 in
private theorem p1022 : Good weight ⟨116,14,1737921,973691123⟩ := join_good p1020 p1021

set_option maxRecDepth 30000 in
private theorem p1023 : Good weight ⟨117,14,787458749,1001921755⟩ := move_good p854 117

set_option maxRecDepth 30000 in
private theorem p1024 : Good weight ⟨117,14,1737921,1001921755⟩ := join_good p1022 p1023

set_option maxRecDepth 30000 in
private theorem p1025 : Good weight ⟨118,14,797041971,1011504977⟩ := move_good p854 118

set_option maxRecDepth 30000 in
private theorem p1026 : Good weight ⟨118,14,1737921,1011504977⟩ := join_good p1024 p1025

set_option maxRecDepth 30000 in
private theorem p1027 : Good weight ⟨119,14,856394966,1070857972⟩ := move_good p854 119

set_option maxRecDepth 30000 in
private theorem p1028 : Good weight ⟨119,14,1737921,1070857972⟩ := join_good p1026 p1027

set_option maxRecDepth 30000 in
private theorem p1029 : Good weight ⟨120,14,876898271,1091361277⟩ := move_good p854 120

set_option maxRecDepth 30000 in
private theorem p1030 : Good weight ⟨120,14,1737921,1091361277⟩ := join_good p1028 p1029

set_option maxRecDepth 30000 in
private theorem p1031 : Good weight ⟨121,14,908342083,1122805089⟩ := move_good p854 121

set_option maxRecDepth 30000 in
private theorem p1032 : Good weight ⟨121,14,1737921,1122805089⟩ := join_good p1030 p1031

set_option maxRecDepth 30000 in
private theorem p1033 : Good weight ⟨122,14,951575909,1166038915⟩ := move_good p854 122

set_option maxRecDepth 30000 in
private theorem p1034 : Good weight ⟨122,14,1737921,1166038915⟩ := join_good p1032 p1033

set_option maxRecDepth 30000 in
private theorem p1035 : Good weight ⟨123,14,1007771065,1222234071⟩ := move_good p854 123

set_option maxRecDepth 30000 in
private theorem p1036 : Good weight ⟨123,14,1737921,1222234071⟩ := join_good p1034 p1035

set_option maxRecDepth 30000 in
private theorem p1037 : Good weight ⟨124,14,1054492919,1268955925⟩ := move_good p854 124

set_option maxRecDepth 30000 in
private theorem p1038 : Good weight ⟨124,14,1737921,1268955925⟩ := join_good p1036 p1037

set_option maxRecDepth 30000 in
private theorem p1039 : Good weight ⟨125,14,1115161618,1329624624⟩ := move_good p854 125

set_option maxRecDepth 30000 in
private theorem p1040 : Good weight ⟨125,14,1737921,1329624624⟩ := join_good p1038 p1039

set_option maxRecDepth 30000 in
private theorem p1041 : Good weight ⟨126,14,1165554236,1380017242⟩ := move_good p854 126

set_option maxRecDepth 30000 in
private theorem p1042 : Good weight ⟨126,14,1737921,1380017242⟩ := join_good p1040 p1041

set_option maxRecDepth 30000 in
private theorem p1043 : Good weight ⟨127,14,1204456593,1418919599⟩ := move_good p854 127

set_option maxRecDepth 30000 in
private theorem p1044 : Good weight ⟨127,14,1737921,1418919599⟩ := join_good p1042 p1043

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


theorem middle : OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro k q first last lower upper
  interval_cases k
  · exact primeSums (n:=127) (by decide) (p1044 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=111) (by decide) (p1012 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=101) (by decide) (p972 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=97) (by decide) (p948 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=93) (by decide) (p916 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=91) (by decide) (p896 q lower (le_trans upper (by decide)))
end NoeMiddleCardinality

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H1_R1.H2 := NoeMiddleCardinality.middle
