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
  (1467814,[1467815,2694898,3778834,4458198,5046357,5592522,6061484,6495069,6863941,7125367,7323110,4648884,5189446,5739715,5977394],[(9,2724137,2724994),(10,2052047,2084574),(10,2094317,2138576),(10,2138578,2164980),(10,2164982,2176702),(10,2176704,2219371),(10,2219373,2248735),(10,2269216,2333252),(10,2371239,2402304),(10,2402306,2442279),(10,2442281,2481776),(10,2485116,2635030),(10,2635032,2664954),(10,2666064,2682845),(10,2682847,2701421),(10,2701423,2720703),(10,2720705,2728434),(10,2728436,2763808),(10,2763810,2771596),(10,2771598,2784725),(10,2795515,2875611),(10,2877237,2913659),(10,2913661,2933773),(10,2965726,2998640),(10,3030296,3053669),(10,3053996,3078142),(10,3078144,3103268),(10,3103270,3121442),(10,3121444,3144396),(11,1796974,3854249),(11,3854251,4126480),(11,4188519,4194488),(11,4215495,4225723),(11,4235849,4239410),(11,4250943,4266855),(11,4270146,4277463),(11,4278479,4285016),(11,4318923,4321069),(11,4321071,4328219),(12,1664574,4648883)])]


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



namespace FourthQuotientCount.DAG.Audit.Broad
open Finset Data
abbrev Segment := ℕ × ℕ
abbrev Ranges := List Segment
abbrev Row := List Ranges

def Valid (w : ℕ → ℕ) (n k : ℕ) (I : ℕ × ℕ) : Prop :=
  Good w ⟨n,k,I.1,I.2⟩

def RowGood (w : ℕ → ℕ) (n : ℕ) (row : Row) : Prop :=
  ∀ k, ∀ I ∈ row[k]?.getD [], Valid w n k I

def insertRange (out : Ranges) (I : ℕ × ℕ) : Ranges :=
  match out with
  | [] => [I]
  | J :: tail =>
    if I.1 ≤ I.2 ∧ J.1 ≤ J.2 ∧ I.1 ≤ J.2+1 ∧ J.1 ≤ I.2+1 then
      (min I.1 J.1,max I.2 J.2) :: tail
    else I :: J :: tail

theorem insertRange_good {w : ℕ → ℕ} {n k : ℕ} {out : Ranges} {I : ℕ × ℕ}
    (old : ∀ J ∈ out, Valid w n k J) (newRange : Valid w n k I) :
    ∀ J ∈ insertRange out I, Valid w n k J := by
  cases out with
  | nil => simpa [insertRange] using newRange
  | cons J tail =>
    simp only [insertRange]
    split
    · rename_i touch
      intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · have head := old J List.mem_cons_self
        intro q h₁ h₂
        change min I.1 J.1 ≤ q at h₁
        change q ≤ max I.2 J.2 at h₂
        by_cases hi : I.1 ≤ q ∧ q ≤ I.2
        · exact newRange q hi.1 hi.2
        · exact head q (by change J.1 ≤ q; omega) (by change q ≤ J.2; omega)
      · exact old b (List.mem_cons_of_mem _ h)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact newRange
      · exact old b h

def orderedInsert (first : Segment → Segment → Bool) (v : Segment) : Ranges → Ranges
  | [] => [v]
  | x :: xs => if first v x then v :: x :: xs else x :: orderedInsert first v xs

def ordered (first : Segment → Segment → Bool) (xs : Ranges) : Ranges :=
  xs.foldr (orderedInsert first) []

theorem mem_orderedInsert (f : Segment → Segment → Bool) (v I : Segment) (xs : Ranges) :
    I ∈ orderedInsert f v xs ↔ I = v ∨ I ∈ xs := by
  induction xs with
  | nil => simp [orderedInsert]
  | cons x xs ih =>
    by_cases h : f v x <;> simp [orderedInsert,h,ih,or_left_comm]

theorem mem_ordered (f : Segment → Segment → Bool) (I : Segment) (xs : Ranges) :
    I ∈ ordered f xs ↔ I ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [ordered,List.foldr_cons,mem_orderedInsert,List.mem_cons] using
      (or_congr_right (a := I=x) ih)

def selectRanges (inbox : Ranges) : Ranges :=
  let sorted := ordered (fun a b => a.1 ≤ b.1) inbox
  let united := sorted.foldl insertRange []
  (ordered (fun a b => b.2-b.1 ≤ a.2-a.1) united).take 64

theorem selectRanges_good {w : ℕ → ℕ} {n k : ℕ} {inbox : Ranges}
    (old : ∀ I ∈ inbox, Valid w n k I) :
    ∀ I ∈ selectRanges inbox, Valid w n k I := by
  have fold (items acc : Ranges) (ha : ∀ I ∈ acc, Valid w n k I)
      (hi : ∀ I ∈ items, Valid w n k I) :
      ∀ I ∈ items.foldl insertRange acc, Valid w n k I := by
    induction items generalizing acc with
    | nil => exact ha
    | cons I rest ih =>
      exact ih _ (insertRange_good ha (hi _ List.mem_cons_self))
        (fun J h => hi J (List.mem_cons_of_mem _ h))
  intro I hI
  apply fold (ordered (fun a b => a.1 ≤ b.1) inbox) [] (by simp)
    (fun J h => old J ((mem_ordered _ _ _).mp h)) I
  exact (mem_ordered _ _ _).mp (List.mem_of_mem_take hI)

def beginnings (w : ℕ → ℕ) : List Band :=
  let a : Band := ⟨51,11,1796974,8465346⟩
  let b : Band := ⟨72,8,15976560,220000000⟩
  [a,flip w a,b,flip w b]

def added (starts : List Band) (n k : ℕ) : Ranges :=
  (starts.filter (fun b => b.n=n ∧ b.k=k)).map (fun b => (b.lo,b.hi))

def stepCell (w : ℕ → ℕ) (starts : List Band) (n k : ℕ) (old : Row) : Ranges :=
  let kept := old[k]?.getD []
  let took := if k=0 then [] else
    (old[k-1]?.getD []).map (fun I => (I.1+w n,I.2+w n))
  selectRanges (kept ++ took ++ added starts (n+1) k)

def advanceRow (w : ℕ → ℕ) (starts : List Band) (n : ℕ) (old : Row) : Row :=
  (List.range (n+2)).map (fun k => stepCell w starts n k old)

theorem advanceRow_good {w : ℕ → ℕ} {starts : List Band} {n : ℕ} {old : Row}
    (fresh : ∀ b ∈ starts, Good w b) (sound : RowGood w n old) :
    RowGood w (n+1) (advanceRow w starts n old) := by
  intro k I hi
  by_cases hk : k < n+2
  · have eq : (advanceRow w starts n old)[k]?.getD [] = stepCell w starts n k old := by
      simp [advanceRow,hk]
    rw [eq] at hi
    apply selectRanges_good (inbox := _) _ I hi
    intro J hJ
    simp only [List.mem_append] at hJ
    rcases hJ with (keep | take) | start
    · intro q h₁ h₂
      exact on_larger_prefix (Nat.le_succ n) (sound k J keep q h₁ h₂)
    · by_cases zero : k=0
      · simp [zero] at take
      · simp only [if_neg zero,List.mem_map] at take
        obtain ⟨a,ha,rfl⟩ := take
        intro q h₁ h₂
        change a.1+w n ≤ q at h₁
        change q ≤ a.2+w n at h₂
        change Reach w (range (n+1)) k q
        have eqk : k = (k-1)+1 := by omega
        rw [Finset.range_add_one,eqk,reach_step (by simp)]
        exact Or.inr ⟨by omega,sound (k-1) a ha (q-w n) (by change a.1 ≤ q-w n; omega)
          (by change q-w n ≤ a.2; omega)⟩
    · simp only [added,List.mem_map,List.mem_filter,decide_eq_true_eq] at start
      obtain ⟨b,⟨hb,hn,hk'⟩,rfl⟩ := start
      rw [←hn,←hk']
      exact fresh b hb
  · have no : (advanceRow w starts n old)[k]? = none :=
      List.getElem?_eq_none (by simpa [advanceRow] using Nat.le_of_not_gt hk)
    simp [no] at hi

end FourthQuotientCount.DAG.Audit.Broad

namespace NoeBulkCardinality

open Finset FourthQuotientCount FourthQuotientCount.DAG FourthQuotientCount.DAG.Audit.Data FourthQuotientCount.DAG.Audit.Broad

private def starts : List Band := [
  ⟨30,9,2724137,2724994⟩,
  ⟨30,10,2052047,2084574⟩,
  ⟨30,10,2094317,2138576⟩,
  ⟨30,10,2138578,2164980⟩,
  ⟨30,10,2164982,2176702⟩,
  ⟨30,10,2176704,2219371⟩,
  ⟨30,10,2219373,2248735⟩,
  ⟨30,10,2269216,2333252⟩,
  ⟨30,10,2371239,2402304⟩,
  ⟨30,10,2402306,2442279⟩,
  ⟨30,10,2442281,2481776⟩,
  ⟨30,10,2485116,2635030⟩,
  ⟨30,10,2635032,2664954⟩,
  ⟨30,10,2666064,2682845⟩,
  ⟨30,10,2682847,2701421⟩,
  ⟨30,10,2701423,2720703⟩,
  ⟨30,10,2720705,2728434⟩,
  ⟨30,10,2728436,2763808⟩,
  ⟨30,10,2763810,2771596⟩,
  ⟨30,10,2771598,2784725⟩,
  ⟨30,10,2795515,2875611⟩,
  ⟨30,10,2877237,2913659⟩,
  ⟨30,10,2913661,2933773⟩,
  ⟨30,10,2965726,2998640⟩,
  ⟨30,10,3030296,3053669⟩,
  ⟨30,10,3053996,3078142⟩,
  ⟨30,10,3078144,3103268⟩,
  ⟨30,10,3103270,3121442⟩,
  ⟨30,10,3121444,3144396⟩,
  ⟨30,11,1796974,3854249⟩,
  ⟨30,11,3854251,4126480⟩,
  ⟨30,11,4188519,4194488⟩,
  ⟨30,11,4215495,4225723⟩,
  ⟨30,11,4235849,4239410⟩,
  ⟨30,11,4250943,4266855⟩,
  ⟨30,11,4270146,4277463⟩,
  ⟨30,11,4278479,4285016⟩,
  ⟨30,11,4318923,4321069⟩,
  ⟨30,11,4321071,4328219⟩,
  ⟨30,12,1664574,4648883⟩,
  ⟨30,21,5272837,5273694⟩,
  ⟨30,20,5913257,5945784⟩,
  ⟨30,20,5859255,5903514⟩,
  ⟨30,20,5832851,5859253⟩,
  ⟨30,20,5821129,5832849⟩,
  ⟨30,20,5778460,5821127⟩,
  ⟨30,20,5749096,5778458⟩,
  ⟨30,20,5664579,5728615⟩,
  ⟨30,20,5595527,5626592⟩,
  ⟨30,20,5555552,5595525⟩,
  ⟨30,20,5516055,5555550⟩,
  ⟨30,20,5362801,5512715⟩,
  ⟨30,20,5332877,5362799⟩,
  ⟨30,20,5314986,5331767⟩,
  ⟨30,20,5296410,5314984⟩,
  ⟨30,20,5277128,5296408⟩,
  ⟨30,20,5269397,5277126⟩,
  ⟨30,20,5234023,5269395⟩,
  ⟨30,20,5226235,5234021⟩,
  ⟨30,20,5213106,5226233⟩,
  ⟨30,20,5122220,5202316⟩,
  ⟨30,20,5084172,5120594⟩,
  ⟨30,20,5064058,5084170⟩,
  ⟨30,20,4999191,5032105⟩,
  ⟨30,20,4944162,4967535⟩,
  ⟨30,20,4919689,4943835⟩,
  ⟨30,20,4894563,4919687⟩,
  ⟨30,20,4876389,4894561⟩,
  ⟨30,20,4853435,4876387⟩,
  ⟨30,19,4143582,6200857⟩,
  ⟨30,19,3871351,4143580⟩,
  ⟨30,19,3803343,3809312⟩,
  ⟨30,19,3772108,3782336⟩,
  ⟨30,19,3758421,3761982⟩,
  ⟨30,19,3730976,3746888⟩,
  ⟨30,19,3720368,3727685⟩,
  ⟨30,19,3712815,3719352⟩,
  ⟨30,19,3676762,3678908⟩,
  ⟨30,19,3669612,3676760⟩,
  ⟨30,18,3348948,6333257⟩
]

private theorem seed0 : Good weight ⟨30,9,2724137,2724994⟩ :=
  FourthSuffixBank.Cert.stage30 (9,2724137,2724994) (by decide +kernel)

private theorem seed1 : Good weight ⟨30,10,2052047,2084574⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2052047,2084574) (by decide +kernel)

private theorem seed2 : Good weight ⟨30,10,2094317,2138576⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2094317,2138576) (by decide +kernel)

private theorem seed3 : Good weight ⟨30,10,2138578,2164980⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2138578,2164980) (by decide +kernel)

private theorem seed4 : Good weight ⟨30,10,2164982,2176702⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2164982,2176702) (by decide +kernel)

private theorem seed5 : Good weight ⟨30,10,2176704,2219371⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2176704,2219371) (by decide +kernel)

private theorem seed6 : Good weight ⟨30,10,2219373,2248735⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2219373,2248735) (by decide +kernel)

private theorem seed7 : Good weight ⟨30,10,2269216,2333252⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2269216,2333252) (by decide +kernel)

private theorem seed8 : Good weight ⟨30,10,2371239,2402304⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2371239,2402304) (by decide +kernel)

private theorem seed9 : Good weight ⟨30,10,2402306,2442279⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2402306,2442279) (by decide +kernel)

private theorem seed10 : Good weight ⟨30,10,2442281,2481776⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2442281,2481776) (by decide +kernel)

private theorem seed11 : Good weight ⟨30,10,2485116,2635030⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2485116,2635030) (by decide +kernel)

private theorem seed12 : Good weight ⟨30,10,2635032,2664954⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2635032,2664954) (by decide +kernel)

private theorem seed13 : Good weight ⟨30,10,2666064,2682845⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2666064,2682845) (by decide +kernel)

private theorem seed14 : Good weight ⟨30,10,2682847,2701421⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2682847,2701421) (by decide +kernel)

private theorem seed15 : Good weight ⟨30,10,2701423,2720703⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2701423,2720703) (by decide +kernel)

private theorem seed16 : Good weight ⟨30,10,2720705,2728434⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2720705,2728434) (by decide +kernel)

private theorem seed17 : Good weight ⟨30,10,2728436,2763808⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2728436,2763808) (by decide +kernel)

private theorem seed18 : Good weight ⟨30,10,2763810,2771596⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2763810,2771596) (by decide +kernel)

private theorem seed19 : Good weight ⟨30,10,2771598,2784725⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2771598,2784725) (by decide +kernel)

private theorem seed20 : Good weight ⟨30,10,2795515,2875611⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2795515,2875611) (by decide +kernel)

private theorem seed21 : Good weight ⟨30,10,2877237,2913659⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2877237,2913659) (by decide +kernel)

private theorem seed22 : Good weight ⟨30,10,2913661,2933773⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2913661,2933773) (by decide +kernel)

private theorem seed23 : Good weight ⟨30,10,2965726,2998640⟩ :=
  FourthSuffixBank.Cert.stage30 (10,2965726,2998640) (by decide +kernel)

private theorem seed24 : Good weight ⟨30,10,3030296,3053669⟩ :=
  FourthSuffixBank.Cert.stage30 (10,3030296,3053669) (by decide +kernel)

private theorem seed25 : Good weight ⟨30,10,3053996,3078142⟩ :=
  FourthSuffixBank.Cert.stage30 (10,3053996,3078142) (by decide +kernel)

private theorem seed26 : Good weight ⟨30,10,3078144,3103268⟩ :=
  FourthSuffixBank.Cert.stage30 (10,3078144,3103268) (by decide +kernel)

private theorem seed27 : Good weight ⟨30,10,3103270,3121442⟩ :=
  FourthSuffixBank.Cert.stage30 (10,3103270,3121442) (by decide +kernel)

private theorem seed28 : Good weight ⟨30,10,3121444,3144396⟩ :=
  FourthSuffixBank.Cert.stage30 (10,3121444,3144396) (by decide +kernel)

private theorem seed29 : Good weight ⟨30,11,1796974,3854249⟩ :=
  FourthSuffixBank.Cert.stage30 (11,1796974,3854249) (by decide +kernel)

private theorem seed30 : Good weight ⟨30,11,3854251,4126480⟩ :=
  FourthSuffixBank.Cert.stage30 (11,3854251,4126480) (by decide +kernel)

private theorem seed31 : Good weight ⟨30,11,4188519,4194488⟩ :=
  FourthSuffixBank.Cert.stage30 (11,4188519,4194488) (by decide +kernel)

private theorem seed32 : Good weight ⟨30,11,4215495,4225723⟩ :=
  FourthSuffixBank.Cert.stage30 (11,4215495,4225723) (by decide +kernel)

private theorem seed33 : Good weight ⟨30,11,4235849,4239410⟩ :=
  FourthSuffixBank.Cert.stage30 (11,4235849,4239410) (by decide +kernel)

private theorem seed34 : Good weight ⟨30,11,4250943,4266855⟩ :=
  FourthSuffixBank.Cert.stage30 (11,4250943,4266855) (by decide +kernel)

private theorem seed35 : Good weight ⟨30,11,4270146,4277463⟩ :=
  FourthSuffixBank.Cert.stage30 (11,4270146,4277463) (by decide +kernel)

private theorem seed36 : Good weight ⟨30,11,4278479,4285016⟩ :=
  FourthSuffixBank.Cert.stage30 (11,4278479,4285016) (by decide +kernel)

private theorem seed37 : Good weight ⟨30,11,4318923,4321069⟩ :=
  FourthSuffixBank.Cert.stage30 (11,4318923,4321069) (by decide +kernel)

private theorem seed38 : Good weight ⟨30,11,4321071,4328219⟩ :=
  FourthSuffixBank.Cert.stage30 (11,4321071,4328219) (by decide +kernel)

private theorem seed39 : Good weight ⟨30,12,1664574,4648883⟩ :=
  FourthSuffixBank.Cert.stage30 (12,1664574,4648883) (by decide +kernel)

private theorem seeds_good : ∀ b ∈ starts, Good weight b := by
  intro b member
  simp only [starts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed0
  · exact seed1
  · exact seed2
  · exact seed3
  · exact seed4
  · exact seed5
  · exact seed6
  · exact seed7
  · exact seed8
  · exact seed9
  · exact seed10
  · exact seed11
  · exact seed12
  · exact seed13
  · exact seed14
  · exact seed15
  · exact seed16
  · exact seed17
  · exact seed18
  · exact seed19
  · exact seed20
  · exact seed21
  · exact seed22
  · exact seed23
  · exact seed24
  · exact seed25
  · exact seed26
  · exact seed27
  · exact seed28
  · exact seed29
  · exact seed30
  · exact seed31
  · exact seed32
  · exact seed33
  · exact seed34
  · exact seed35
  · exact seed36
  · exact seed37
  · exact seed38
  · exact seed39
  · have eq : ⟨30,21,5272837,5273694⟩ = flip weight ⟨30,9,2724137,2724994⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed0
  · have eq : ⟨30,20,5913257,5945784⟩ = flip weight ⟨30,10,2052047,2084574⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed1
  · have eq : ⟨30,20,5859255,5903514⟩ = flip weight ⟨30,10,2094317,2138576⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed2
  · have eq : ⟨30,20,5832851,5859253⟩ = flip weight ⟨30,10,2138578,2164980⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed3
  · have eq : ⟨30,20,5821129,5832849⟩ = flip weight ⟨30,10,2164982,2176702⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed4
  · have eq : ⟨30,20,5778460,5821127⟩ = flip weight ⟨30,10,2176704,2219371⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed5
  · have eq : ⟨30,20,5749096,5778458⟩ = flip weight ⟨30,10,2219373,2248735⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed6
  · have eq : ⟨30,20,5664579,5728615⟩ = flip weight ⟨30,10,2269216,2333252⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed7
  · have eq : ⟨30,20,5595527,5626592⟩ = flip weight ⟨30,10,2371239,2402304⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed8
  · have eq : ⟨30,20,5555552,5595525⟩ = flip weight ⟨30,10,2402306,2442279⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed9
  · have eq : ⟨30,20,5516055,5555550⟩ = flip weight ⟨30,10,2442281,2481776⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed10
  · have eq : ⟨30,20,5362801,5512715⟩ = flip weight ⟨30,10,2485116,2635030⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed11
  · have eq : ⟨30,20,5332877,5362799⟩ = flip weight ⟨30,10,2635032,2664954⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed12
  · have eq : ⟨30,20,5314986,5331767⟩ = flip weight ⟨30,10,2666064,2682845⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed13
  · have eq : ⟨30,20,5296410,5314984⟩ = flip weight ⟨30,10,2682847,2701421⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed14
  · have eq : ⟨30,20,5277128,5296408⟩ = flip weight ⟨30,10,2701423,2720703⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed15
  · have eq : ⟨30,20,5269397,5277126⟩ = flip weight ⟨30,10,2720705,2728434⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed16
  · have eq : ⟨30,20,5234023,5269395⟩ = flip weight ⟨30,10,2728436,2763808⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed17
  · have eq : ⟨30,20,5226235,5234021⟩ = flip weight ⟨30,10,2763810,2771596⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed18
  · have eq : ⟨30,20,5213106,5226233⟩ = flip weight ⟨30,10,2771598,2784725⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed19
  · have eq : ⟨30,20,5122220,5202316⟩ = flip weight ⟨30,10,2795515,2875611⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed20
  · have eq : ⟨30,20,5084172,5120594⟩ = flip weight ⟨30,10,2877237,2913659⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed21
  · have eq : ⟨30,20,5064058,5084170⟩ = flip weight ⟨30,10,2913661,2933773⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed22
  · have eq : ⟨30,20,4999191,5032105⟩ = flip weight ⟨30,10,2965726,2998640⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed23
  · have eq : ⟨30,20,4944162,4967535⟩ = flip weight ⟨30,10,3030296,3053669⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed24
  · have eq : ⟨30,20,4919689,4943835⟩ = flip weight ⟨30,10,3053996,3078142⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed25
  · have eq : ⟨30,20,4894563,4919687⟩ = flip weight ⟨30,10,3078144,3103268⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed26
  · have eq : ⟨30,20,4876389,4894561⟩ = flip weight ⟨30,10,3103270,3121442⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed27
  · have eq : ⟨30,20,4853435,4876387⟩ = flip weight ⟨30,10,3121444,3144396⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed28
  · have eq : ⟨30,19,4143582,6200857⟩ = flip weight ⟨30,11,1796974,3854249⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed29
  · have eq : ⟨30,19,3871351,4143580⟩ = flip weight ⟨30,11,3854251,4126480⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed30
  · have eq : ⟨30,19,3803343,3809312⟩ = flip weight ⟨30,11,4188519,4194488⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed31
  · have eq : ⟨30,19,3772108,3782336⟩ = flip weight ⟨30,11,4215495,4225723⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed32
  · have eq : ⟨30,19,3758421,3761982⟩ = flip weight ⟨30,11,4235849,4239410⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed33
  · have eq : ⟨30,19,3730976,3746888⟩ = flip weight ⟨30,11,4250943,4266855⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed34
  · have eq : ⟨30,19,3720368,3727685⟩ = flip weight ⟨30,11,4270146,4277463⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed35
  · have eq : ⟨30,19,3712815,3719352⟩ = flip weight ⟨30,11,4278479,4285016⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed36
  · have eq : ⟨30,19,3676762,3678908⟩ = flip weight ⟨30,11,4318923,4321069⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed37
  · have eq : ⟨30,19,3669612,3676760⟩ = flip weight ⟨30,11,4321071,4328219⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed38
  · have eq : ⟨30,18,3348948,6333257⟩ = flip weight ⟨30,12,1664574,4648883⟩ := by decide +kernel
    rw [eq]
    exact flip_good seed39

private def rows29 : Row := []
private theorem checked29 : RowGood weight 29 rows29 := by
  intro k I h
  simp [rows29] at h

private def rows30 : Row := eval% (advanceRow weight starts 29 rows29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked30 : RowGood weight 30 rows30 :=
  (show rows30 = advanceRow weight starts 29 rows29 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked29

private def rows31 : Row := eval% (advanceRow weight starts 30 rows30)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked31 : RowGood weight 31 rows31 :=
  (show rows31 = advanceRow weight starts 30 rows30 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked30

private def rows32 : Row := eval% (advanceRow weight starts 31 rows31)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked32 : RowGood weight 32 rows32 :=
  (show rows32 = advanceRow weight starts 31 rows31 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked31

private def rows33 : Row := eval% (advanceRow weight starts 32 rows32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked33 : RowGood weight 33 rows33 :=
  (show rows33 = advanceRow weight starts 32 rows32 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked32

private def rows34 : Row := eval% (advanceRow weight starts 33 rows33)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked34 : RowGood weight 34 rows34 :=
  (show rows34 = advanceRow weight starts 33 rows33 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked33

private def rows35 : Row := eval% (advanceRow weight starts 34 rows34)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked35 : RowGood weight 35 rows35 :=
  (show rows35 = advanceRow weight starts 34 rows34 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked34

private def rows36 : Row := eval% (advanceRow weight starts 35 rows35)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked36 : RowGood weight 36 rows36 :=
  (show rows36 = advanceRow weight starts 35 rows35 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked35

private def rows37 : Row := eval% (advanceRow weight starts 36 rows36)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked37 : RowGood weight 37 rows37 :=
  (show rows37 = advanceRow weight starts 36 rows36 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked36

private def rows38 : Row := eval% (advanceRow weight starts 37 rows37)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked38 : RowGood weight 38 rows38 :=
  (show rows38 = advanceRow weight starts 37 rows37 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked37

private def rows39 : Row := eval% (advanceRow weight starts 38 rows38)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked39 : RowGood weight 39 rows39 :=
  (show rows39 = advanceRow weight starts 38 rows38 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked38

private def rows40 : Row := eval% (advanceRow weight starts 39 rows39)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked40 : RowGood weight 40 rows40 :=
  (show rows40 = advanceRow weight starts 39 rows39 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked39

private def rows41 : Row := eval% (advanceRow weight starts 40 rows40)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked41 : RowGood weight 41 rows41 :=
  (show rows41 = advanceRow weight starts 40 rows40 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked40

private def rows42 : Row := eval% (advanceRow weight starts 41 rows41)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked42 : RowGood weight 42 rows42 :=
  (show rows42 = advanceRow weight starts 41 rows41 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked41

private def rows43 : Row := eval% (advanceRow weight starts 42 rows42)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked43 : RowGood weight 43 rows43 :=
  (show rows43 = advanceRow weight starts 42 rows42 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked42

private def rows44 : Row := eval% (advanceRow weight starts 43 rows43)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked44 : RowGood weight 44 rows44 :=
  (show rows44 = advanceRow weight starts 43 rows43 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked43

private def rows45 : Row := eval% (advanceRow weight starts 44 rows44)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked45 : RowGood weight 45 rows45 :=
  (show rows45 = advanceRow weight starts 44 rows44 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked44

private def rows46 : Row := eval% (advanceRow weight starts 45 rows45)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked46 : RowGood weight 46 rows46 :=
  (show rows46 = advanceRow weight starts 45 rows45 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked45

private def rows47 : Row := eval% (advanceRow weight starts 46 rows46)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked47 : RowGood weight 47 rows47 :=
  (show rows47 = advanceRow weight starts 46 rows46 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked46

private def rows48 : Row := eval% (advanceRow weight starts 47 rows47)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked48 : RowGood weight 48 rows48 :=
  (show rows48 = advanceRow weight starts 47 rows47 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked47

private def rows49 : Row := eval% (advanceRow weight starts 48 rows48)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked49 : RowGood weight 49 rows49 :=
  (show rows49 = advanceRow weight starts 48 rows48 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked48

private def rows50 : Row := eval% (advanceRow weight starts 49 rows49)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked50 : RowGood weight 50 rows50 :=
  (show rows50 = advanceRow weight starts 49 rows49 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked49

private def rows51 : Row := eval% (advanceRow weight starts 50 rows50)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked51 : RowGood weight 51 rows51 :=
  (show rows51 = advanceRow weight starts 50 rows50 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked50

private def rows52 : Row := eval% (advanceRow weight starts 51 rows51)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked52 : RowGood weight 52 rows52 :=
  (show rows52 = advanceRow weight starts 51 rows51 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked51

private def rows53 : Row := eval% (advanceRow weight starts 52 rows52)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked53 : RowGood weight 53 rows53 :=
  (show rows53 = advanceRow weight starts 52 rows52 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked52

private def rows54 : Row := eval% (advanceRow weight starts 53 rows53)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked54 : RowGood weight 54 rows54 :=
  (show rows54 = advanceRow weight starts 53 rows53 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked53

private def rows55 : Row := eval% (advanceRow weight starts 54 rows54)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked55 : RowGood weight 55 rows55 :=
  (show rows55 = advanceRow weight starts 54 rows54 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked54

private def rows56 : Row := eval% (advanceRow weight starts 55 rows55)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked56 : RowGood weight 56 rows56 :=
  (show rows56 = advanceRow weight starts 55 rows55 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked55

private def rows57 : Row := eval% (advanceRow weight starts 56 rows56)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked57 : RowGood weight 57 rows57 :=
  (show rows57 = advanceRow weight starts 56 rows56 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked56

private def rows58 : Row := eval% (advanceRow weight starts 57 rows57)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked58 : RowGood weight 58 rows58 :=
  (show rows58 = advanceRow weight starts 57 rows57 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked57

private def rows59 : Row := eval% (advanceRow weight starts 58 rows58)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked59 : RowGood weight 59 rows59 :=
  (show rows59 = advanceRow weight starts 58 rows58 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked58

private def rows60 : Row := eval% (advanceRow weight starts 59 rows59)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked60 : RowGood weight 60 rows60 :=
  (show rows60 = advanceRow weight starts 59 rows59 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked59

private def rows61 : Row := eval% (advanceRow weight starts 60 rows60)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked61 : RowGood weight 61 rows61 :=
  (show rows61 = advanceRow weight starts 60 rows60 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked60

private def rows62 : Row := eval% (advanceRow weight starts 61 rows61)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked62 : RowGood weight 62 rows62 :=
  (show rows62 = advanceRow weight starts 61 rows61 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked61

private def rows63 : Row := eval% (advanceRow weight starts 62 rows62)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked63 : RowGood weight 63 rows63 :=
  (show rows63 = advanceRow weight starts 62 rows62 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked62

private def rows64 : Row := eval% (advanceRow weight starts 63 rows63)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked64 : RowGood weight 64 rows64 :=
  (show rows64 = advanceRow weight starts 63 rows63 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked63

private def rows65 : Row := eval% (advanceRow weight starts 64 rows64)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked65 : RowGood weight 65 rows65 :=
  (show rows65 = advanceRow weight starts 64 rows64 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked64

private def rows66 : Row := eval% (advanceRow weight starts 65 rows65)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked66 : RowGood weight 66 rows66 :=
  (show rows66 = advanceRow weight starts 65 rows65 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked65

private def rows67 : Row := eval% (advanceRow weight starts 66 rows66)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked67 : RowGood weight 67 rows67 :=
  (show rows67 = advanceRow weight starts 66 rows66 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked66

private def rows68 : Row := eval% (advanceRow weight starts 67 rows67)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked68 : RowGood weight 68 rows68 :=
  (show rows68 = advanceRow weight starts 67 rows67 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked67

private def rows69 : Row := eval% (advanceRow weight starts 68 rows68)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked69 : RowGood weight 69 rows69 :=
  (show rows69 = advanceRow weight starts 68 rows68 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked68

private def rows70 : Row := eval% (advanceRow weight starts 69 rows69)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked70 : RowGood weight 70 rows70 :=
  (show rows70 = advanceRow weight starts 69 rows69 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked69

private def rows71 : Row := eval% (advanceRow weight starts 70 rows70)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked71 : RowGood weight 71 rows71 :=
  (show rows71 = advanceRow weight starts 70 rows70 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked70

private def rows72 : Row := eval% (advanceRow weight starts 71 rows71)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked72 : RowGood weight 72 rows72 :=
  (show rows72 = advanceRow weight starts 71 rows71 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked71

private def rows73 : Row := eval% (advanceRow weight starts 72 rows72)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked73 : RowGood weight 73 rows73 :=
  (show rows73 = advanceRow weight starts 72 rows72 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked72

private def rows74 : Row := eval% (advanceRow weight starts 73 rows73)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked74 : RowGood weight 74 rows74 :=
  (show rows74 = advanceRow weight starts 73 rows73 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked73

private def rows75 : Row := eval% (advanceRow weight starts 74 rows74)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked75 : RowGood weight 75 rows75 :=
  (show rows75 = advanceRow weight starts 74 rows74 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked74

private def rows76 : Row := eval% (advanceRow weight starts 75 rows75)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked76 : RowGood weight 76 rows76 :=
  (show rows76 = advanceRow weight starts 75 rows75 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked75

private def rows77 : Row := eval% (advanceRow weight starts 76 rows76)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked77 : RowGood weight 77 rows77 :=
  (show rows77 = advanceRow weight starts 76 rows76 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked76

private def rows78 : Row := eval% (advanceRow weight starts 77 rows77)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked78 : RowGood weight 78 rows78 :=
  (show rows78 = advanceRow weight starts 77 rows77 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked77

private def rows79 : Row := eval% (advanceRow weight starts 78 rows78)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked79 : RowGood weight 79 rows79 :=
  (show rows79 = advanceRow weight starts 78 rows78 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked78

private def rows80 : Row := eval% (advanceRow weight starts 79 rows79)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked80 : RowGood weight 80 rows80 :=
  (show rows80 = advanceRow weight starts 79 rows79 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked79

private def rows81 : Row := eval% (advanceRow weight starts 80 rows80)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked81 : RowGood weight 81 rows81 :=
  (show rows81 = advanceRow weight starts 80 rows80 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked80

private def rows82 : Row := eval% (advanceRow weight starts 81 rows81)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked82 : RowGood weight 82 rows82 :=
  (show rows82 = advanceRow weight starts 81 rows81 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked81

private def rows83 : Row := eval% (advanceRow weight starts 82 rows82)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked83 : RowGood weight 83 rows83 :=
  (show rows83 = advanceRow weight starts 82 rows82 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked82

private def rows84 : Row := eval% (advanceRow weight starts 83 rows83)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked84 : RowGood weight 84 rows84 :=
  (show rows84 = advanceRow weight starts 83 rows83 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked83

private def rows85 : Row := eval% (advanceRow weight starts 84 rows84)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked85 : RowGood weight 85 rows85 :=
  (show rows85 = advanceRow weight starts 84 rows84 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked84

private def rows86 : Row := eval% (advanceRow weight starts 85 rows85)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked86 : RowGood weight 86 rows86 :=
  (show rows86 = advanceRow weight starts 85 rows85 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked85

private def rows87 : Row := eval% (advanceRow weight starts 86 rows86)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checked87 : RowGood weight 87 rows87 :=
  (show rows87 = advanceRow weight starts 86 rows86 by decide +kernel).symm ▸
    advanceRow_good seeds_good checked86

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

theorem coverage : OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro k q first last lower upper
  interval_cases k
  · have mem : (5213106,1462318971) ∈ rows87[20]?.getD [] := by decide +kernel
    exact primeSums (n:=87) (by decide) (checked87 20 _ mem q (by change 5213106 ≤ q; exact le_trans (by decide) lower) (by change q ≤ 1462318971; exact le_trans upper (by decide)))
  · have mem : (6888298,1437101387) ∈ rows85[21]?.getD [] := by decide +kernel
    exact primeSums (n:=85) (by decide) (checked85 21 _ mem q (by change 6888298 ≤ q; exact le_trans (by decide) lower) (by change q ≤ 1437101387; exact le_trans upper (by decide)))
  · have mem : (8924092,1465142318) ∈ rows84[22]?.getD [] := by decide +kernel
    exact primeSums (n:=84) (by decide) (checked84 22 _ mem q (by change 8924092 ≤ q; exact le_trans (by decide) lower) (by change q ≤ 1465142318; exact le_trans upper (by decide)))
  · have mem : (10988402,1473444905) ∈ rows83[23]?.getD [] := by decide +kernel
    exact primeSums (n:=83) (by decide) (checked83 23 _ mem q (by change 10988402 ≤ q; exact le_trans (by decide) lower) (by change q ≤ 1473444905; exact le_trans upper (by decide)))
  · have mem : (13540874,1467232704) ∈ rows82[24]?.getD [] := by decide +kernel
    exact primeSums (n:=82) (by decide) (checked82 24 _ mem q (by change 13540874 ≤ q; exact le_trans (by decide) lower) (by change q ≤ 1467232704; exact le_trans upper (by decide)))
  · have mem : (16610951,1450615629) ∈ rows81[25]?.getD [] := by decide +kernel
    exact primeSums (n:=81) (by decide) (checked81 25 _ mem q (by change 16610951 ≤ q; exact le_trans (by decide) lower) (by change q ≤ 1450615629; exact le_trans upper (by decide)))
  · have mem : (19821845,1425495693) ∈ rows80[26]?.getD [] := by decide +kernel
    exact primeSums (n:=80) (by decide) (checked80 26 _ mem q (by change 19821845 ≤ q; exact le_trans (by decide) lower) (by change q ≤ 1425495693; exact le_trans upper (by decide)))
  · have mem : (23737294,1479108075) ∈ rows80[27]?.getD [] := by decide +kernel
    exact primeSums (n:=80) (by decide) (checked80 27 _ mem q (by change 23737294 ≤ q; exact le_trans (by decide) lower) (by change q ≤ 1479108075; exact le_trans upper (by decide)))
  · have mem : (27732869,1429035808) ∈ rows79[28]?.getD [] := by decide +kernel
    exact primeSums (n:=79) (by decide) (checked79 28 _ mem q (by change 27732869 ≤ q; exact le_trans (by decide) lower) (by change q ≤ 1429035808; exact le_trans upper (by decide)))
  · have mem : (33091215,1473435365) ∈ rows79[29]?.getD [] := by decide +kernel
    exact primeSums (n:=79) (by decide) (checked79 29 _ mem q (by change 33091215 ≤ q; exact le_trans (by decide) lower) (by change q ≤ 1473435365; exact le_trans upper (by decide)))
  · have mem : (38029187,1507602085) ∈ rows79[30]?.getD [] := by decide +kernel
    exact primeSums (n:=79) (by decide) (checked79 30 _ mem q (by change 38029187 ≤ q; exact le_trans (by decide) lower) (by change q ≤ 1507602085; exact le_trans upper (by decide)))
  · have mem : (43852875,1443387838) ∈ rows78[31]?.getD [] := by decide +kernel
    exact primeSums (n:=78) (by decide) (checked78 31 _ mem q (by change 43852875 ≤ q; exact le_trans (by decide) lower) (by change q ≤ 1443387838; exact le_trans upper (by decide)))

end NoeBulkCardinality

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H1_R1.H3 := NoeBulkCardinality.coverage
