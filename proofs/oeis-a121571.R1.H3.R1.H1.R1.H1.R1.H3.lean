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
  (1467814,[1467815,2694898,3778834,4458198,5046357,5592522,6061484,6495069,6863941,7125367,7323110,4648884,5189446,5739715,5977394],[(9,2724137,2724994),(10,1525846,1530917),(10,1691430,1704142),(10,1880990,1894420),(10,1894422,1912503),(10,1927091,1947385),(10,1967521,2020662),(10,2020664,2052045),(10,2052047,2084574),(10,2094317,2138576),(10,2138578,2164980),(10,2164982,2176702),(10,2176704,2219371),(10,2219373,2248735),(10,2269216,2333252),(10,2349110,2371237),(10,2371239,2402304),(10,2402306,2442279),(10,2442281,2481776),(10,2485116,2635030),(10,2635032,2664954),(10,2666064,2682845),(10,2682847,2701421),(10,2701423,2720703),(10,2720705,2728434),(10,2728436,2763808),(10,2763810,2771596),(10,2771598,2784725),(10,2795515,2875611),(10,2877237,2913659),(10,2913661,2933773),(10,2936697,2941869),(10,2965726,2998640),(10,2998642,3018126),(10,3018128,3030294),(10,3030296,3053669),(10,3053996,3078142),(10,3078144,3103268),(10,3103270,3121442),(10,3121444,3144396),(10,3219903,3227443),(10,3262696,3270942),(10,3278856,3291491),(10,3369916,3380558),(10,3548241,3552114),(11,1796974,3854249),(11,3854251,4126480),(11,4188519,4194488),(11,4215495,4225723),(11,4235849,4239410),(11,4250943,4266855),(11,4270146,4277463),(11,4278479,4285016),(11,4318923,4321069),(11,4321071,4328219),(11,4431561,4433538),(11,4467095,4470107),(11,4487494,4489731),(11,4489733,4492842),(12,1664574,4648883),(13,1625470,5189445),(14,1737921,5739714),(15,2020438,5977393)]),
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
  (6534330,[6534331,12809908,18591108,24136372,28608385,32885992,36618263,39859081,42800380,45331935,47498125],[(11,1796974,30358099)]),
  (8258831,[8258832,14793162,21068739,26849939,32395203,36867216,41144823,44877094,48117912,51059211,53590766],[(11,1796974,34583004)]),
  (10304056,[10304057,18562888,25097218,31372795,37153995,42699259,47171272,51448879,55181150,58421968,61363267],[(11,1796974,39810330)]),
  (11063491,[11063492,21367548,29626379,36160709,42436286,48217486,53762750,58234763,62512370,66244641,69485459],[(11,1796974,44440981)]),
  (11458577,[11458578,22522069,32826125,41084956,47619286,53894863,59676063,65221327,69693340,73970947,77703218],[(11,1796974,50498699)]),
  (12280398,[12280399,23738976,34802467,45106523,53365354,59899684,66175261,71956461,77501725,81973738,86251345],[(11,1796974,56131326)]),
  (13595036,[13595037,25875435,37334012,48397503,58701559,66960390,73494720,79770297,85551497,91096761,95568774],[(11,1796974,61674023)]),
  (14055844,[14055845,27650881,39931279,51389856,62453347,72757403,81016234,87550564,93826141,99607341,105152605],[(11,1796974,68253019)]),
  (16538025,[16538026,30593870,44188906,56469304,67927881,78991372,89295428,97554259,104088589,110364166,116145366],[(11,1796974,75850871)]),
  (18176960,[18176961,34714986,48770830,62365866,74646264,86104841,97168332,107472388,115731219,122265549,128541126],[(11,1796974,82183027)]),
  (19934794,[19934795,38111755,54649780,68705624,82300660,94581058,106039635,117103126,127407182,135666013,142200343],[(11,1796974,93053469)]),
  (21817143,[21817144,41751938,59928898,76466923,90522767,104117803,116398201,127856778,138920269,149224325,157483156],[(11,1796974,101673064)]),
  (22473252,[19818668,44290396,64225190,82402150,98940175,112996019,126591055,138871453,150330030,161393521,171697577],[(11,1796974,111416070)]),
  (24530581,[4357895,44349249,68820977,88755771,106932731,123470756,137526600,151121636,163402034,174860611,185924102],[(11,1796974,120291651)]),
  (25978498,[0,30336393,70327747,94799475,114734269,132911229,149449254,163505098,177100134,189380532,200839109],[(11,1796974,132000894)]),
  (26726033,[0,14987263,57062426,97053780,121525508,141460302,159637262,176175287,190231131,203826167,216106565],[(11,1796974,142523112)]),
  (30708545,[0,0,45695808,87770971,127762325,152234053,172168847,190345807,206883832,220000001,220000001],[(11,1796974,153957533)]),
  (37011975,[0,0,32692730,82707783,124782946,164774300,189246028,209180822,220000001,220000001,220000001],[(11,1796974,171888318)]),
  (38978966,[0,0,17930372,71671696,121686749,163761912,203753266,220000001,220000001,220000001,220000001],[(11,1796974,186235927)]),
  (39991354,[0,0,0,57921726,111663050,161678103,203753266,220000001,220000001,220000001,220000001],[(11,1796974,202931593)]),
  (42075163,[0,0,0,39587192,99996889,153738213,203753266,220000001,220000001,220000001,220000001],[(10,2094317,185392425),(11,1796974,220000000)]),
  (50015053,[0,0,0,27787730,89602245,150011942,203753266,220000001,220000001,220000001],[(9,4125174,166658874),(10,2094317,205484133)]),
  (53741324,[0,0,0,16831542,81529054,143343569,203753266,220000001,220000001,220000001],[(9,4125174,179766350),(10,2094317,220000000)]),
  (60409697,[0,0,0,8031605,77241239,141938751,203753266,220000001,220000001],[(9,4125174,197260931)]),
  (61814515,[0,0,0,0,69846120,139055754,203753266,220000001,220000001],[(9,4125174,215140409)]),
  (64697512,[0,0,0,0,58955604,134543632,203753266,220000001,220000001],[(8,15976560,161551146),(9,4125174,220000000)]),
  (69209634,[0,0,0,0,47511577,128165238,203753266,220000001],[(8,15976560,178358927)])]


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
noncomputable def n69_0 : List Nat := eval% proposed (capsSchedule.take 69) 0 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n69_3 : List Nat := eval% proposed (capsSchedule.take 69) 3 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def n69_6 : List Nat := eval% proposed (capsSchedule.take 69) 6 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
noncomputable def r69 : List Nat := n69_0 ++ n69_3 ++ n69_6
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem len69 : r69.length = 9 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem one69 : field r69 0 = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge69_0 : field r69 0 = valueAt ((capsSchedule.drop 67).take 2).reverse 0 r67 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge69_1 : field r69 1 = valueAt ((capsSchedule.drop 67).take 2).reverse 1 r67 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge69_2 : field r69 2 = valueAt ((capsSchedule.drop 67).take 2).reverse 2 r67 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge69_3 : field r69 3 = valueAt ((capsSchedule.drop 67).take 2).reverse 3 r67 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge69_4 : field r69 4 = valueAt ((capsSchedule.drop 67).take 2).reverse 4 r67 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge69_5 : field r69 5 = valueAt ((capsSchedule.drop 67).take 2).reverse 5 r67 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge69_6 : field r69 6 = valueAt ((capsSchedule.drop 67).take 2).reverse 6 r67 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge69_7 : field r69 7 = valueAt ((capsSchedule.drop 67).take 2).reverse 7 r67 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem edge69_8 : field r69 8 = valueAt ((capsSchedule.drop 67).take 2).reverse 8 r67 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem ok69 : valid weight 69 r69 := by
  have shape : 67 + ((capsSchedule.drop 67).take 2).length = 69 := by decide +kernel
  rw [←shape]
  apply checkpoint_valid 67 ((capsSchedule.drop 67).take 2) r67 r69 (by decide +kernel) ok67 one67
  intro k hk; rw [len69] at hk
  interval_cases k
  · exact edge69_0
  · exact edge69_1
  · exact edge69_2
  · exact edge69_3
  · exact edge69_4
  · exact edge69_5
  · exact edge69_6
  · exact edge69_7
  · exact edge69_8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage30 : StageGood 30 := stage_from ok30 one30 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage43 : StageGood 43 := stage_from ok43 one43 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage44 : StageGood 44 := stage_from ok43 one43 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage45 : StageGood 45 := stage_from ok43 one43 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage46 : StageGood 46 := stage_from ok46 one46 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage47 : StageGood 47 := stage_from ok46 one46 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage48 : StageGood 48 := stage_from ok46 one46 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage49 : StageGood 49 := stage_from ok49 one49 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage50 : StageGood 50 := stage_from ok49 one49 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage51 : StageGood 51 := stage_from ok49 one49 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage52 : StageGood 52 := stage_from ok52 one52 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage53 : StageGood 53 := stage_from ok52 one52 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage54 : StageGood 54 := stage_from ok52 one52 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage55 : StageGood 55 := stage_from ok55 one55 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage56 : StageGood 56 := stage_from ok55 one55 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage57 : StageGood 57 := stage_from ok55 one55 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage58 : StageGood 58 := stage_from ok58 one58 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage59 : StageGood 59 := stage_from ok58 one58 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage60 : StageGood 60 := stage_from ok58 one58 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage61 : StageGood 61 := stage_from ok61 one61 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage62 : StageGood 62 := stage_from ok61 one61 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage63 : StageGood 63 := stage_from ok63 one63 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage64 : StageGood 64 := stage_from ok63 one63 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage65 : StageGood 65 := stage_from ok65 one65 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage66 : StageGood 66 := stage_from ok65 one65 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage67 : StageGood 67 := stage_from ok67 one67 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage68 : StageGood 68 := stage_from ok67 one67 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem stage69 : StageGood 69 := stage_from ok69 one69 (by decide +kernel) (by decide +kernel) (by decide +kernel)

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





namespace NoeScalarCardinality

open Finset FourthQuotientCount FourthQuotientCount.DAG FourthQuotientCount.DAG.Audit.Data

set_option maxRecDepth 30000 in
private theorem p0 : Good weight ⟨30,14,1737921,5739714⟩ := FourthSuffixBank.Cert.stage30 (14,1737921,5739714) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p1 : Good weight ⟨30,13,1625470,5189445⟩ := FourthSuffixBank.Cert.stage30 (13,1625470,5189445) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p2 : Good weight ⟨31,14,3180891,6744866⟩ := move_good p1 31

set_option maxRecDepth 30000 in
private theorem p3 : Good weight ⟨31,14,1737921,6744866⟩ := join_good p0 p2

set_option maxRecDepth 30000 in
private theorem p4 : Good weight ⟨30,12,1664574,4648883⟩ := FourthSuffixBank.Cert.stage30 (12,1664574,4648883) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p5 : Good weight ⟨31,13,3219995,6204304⟩ := move_good p4 31

set_option maxRecDepth 30000 in
private theorem p6 : Good weight ⟨31,13,1625470,6204304⟩ := join_good p1 p5

set_option maxRecDepth 30000 in
private theorem p7 : Good weight ⟨32,14,3679155,8257989⟩ := move_good p6 32

set_option maxRecDepth 30000 in
private theorem p8 : Good weight ⟨32,14,1737921,8257989⟩ := join_good p3 p7

set_option maxRecDepth 30000 in
private theorem p9 : Good weight ⟨30,11,1796974,3854249⟩ := FourthSuffixBank.Cert.stage30 (11,1796974,3854249) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p10 : Good weight ⟨31,12,3352395,5409670⟩ := move_good p9 31

set_option maxRecDepth 30000 in
private theorem p11 : Good weight ⟨31,12,1664574,5409670⟩ := join_good p4 p10

set_option maxRecDepth 30000 in
private theorem p12 : Good weight ⟨32,13,3718259,7463355⟩ := move_good p11 32

set_option maxRecDepth 30000 in
private theorem p13 : Good weight ⟨32,13,1625470,7463355⟩ := join_good p6 p12

set_option maxRecDepth 30000 in
private theorem p14 : Good weight ⟨33,14,3791660,9629545⟩ := move_good p13 33

set_option maxRecDepth 30000 in
private theorem p15 : Good weight ⟨33,14,1737921,9629545⟩ := join_good p8 p14

set_option maxRecDepth 30000 in
private theorem p16 : Good weight ⟨30,10,2269216,2333252⟩ := FourthSuffixBank.Cert.stage30 (10,2269216,2333252) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p17 : Good weight ⟨31,11,3824637,3888673⟩ := move_good p16 31

set_option maxRecDepth 30000 in
private theorem p18 : Good weight ⟨30,11,3854251,4126480⟩ := FourthSuffixBank.Cert.stage30 (11,3854251,4126480) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p19 : Good weight ⟨30,10,2485116,2635030⟩ := FourthSuffixBank.Cert.stage30 (10,2485116,2635030) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p20 : Good weight ⟨31,11,4040537,4190451⟩ := move_good p19 31

set_option maxRecDepth 30000 in
private theorem p21 : Good weight ⟨30,11,4188519,4194488⟩ := FourthSuffixBank.Cert.stage30 (11,4188519,4194488) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p22 : Good weight ⟨30,10,2635032,2664954⟩ := FourthSuffixBank.Cert.stage30 (10,2635032,2664954) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p23 : Good weight ⟨31,11,4190453,4220375⟩ := move_good p22 31

set_option maxRecDepth 30000 in
private theorem p24 : Good weight ⟨30,11,4215495,4225723⟩ := FourthSuffixBank.Cert.stage30 (11,4215495,4225723) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p25 : Good weight ⟨30,10,2666064,2682845⟩ := FourthSuffixBank.Cert.stage30 (10,2666064,2682845) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p26 : Good weight ⟨31,11,4221485,4238266⟩ := move_good p25 31

set_option maxRecDepth 30000 in
private theorem p27 : Good weight ⟨30,11,4235849,4239410⟩ := FourthSuffixBank.Cert.stage30 (11,4235849,4239410) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p28 : Good weight ⟨30,10,2682847,2701421⟩ := FourthSuffixBank.Cert.stage30 (10,2682847,2701421) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p29 : Good weight ⟨31,11,4238268,4256842⟩ := move_good p28 31

set_option maxRecDepth 30000 in
private theorem p30 : Good weight ⟨30,11,4250943,4266855⟩ := FourthSuffixBank.Cert.stage30 (11,4250943,4266855) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p31 : Good weight ⟨30,10,2701423,2720703⟩ := FourthSuffixBank.Cert.stage30 (10,2701423,2720703) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p32 : Good weight ⟨31,11,4256844,4276124⟩ := move_good p31 31

set_option maxRecDepth 30000 in
private theorem p33 : Good weight ⟨30,11,4270146,4277463⟩ := FourthSuffixBank.Cert.stage30 (11,4270146,4277463) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p34 : Good weight ⟨30,10,2720705,2728434⟩ := FourthSuffixBank.Cert.stage30 (10,2720705,2728434) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p35 : Good weight ⟨31,11,4276126,4283855⟩ := move_good p34 31

set_option maxRecDepth 30000 in
private theorem p36 : Good weight ⟨30,11,4278479,4285016⟩ := FourthSuffixBank.Cert.stage30 (11,4278479,4285016) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p37 : Good weight ⟨30,10,2728436,2763808⟩ := FourthSuffixBank.Cert.stage30 (10,2728436,2763808) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p38 : Good weight ⟨31,11,4283857,4319229⟩ := move_good p37 31

set_option maxRecDepth 30000 in
private theorem p39 : Good weight ⟨30,11,4318923,4321069⟩ := FourthSuffixBank.Cert.stage30 (11,4318923,4321069) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p40 : Good weight ⟨30,10,2763810,2771596⟩ := FourthSuffixBank.Cert.stage30 (10,2763810,2771596) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p41 : Good weight ⟨31,11,4319231,4327017⟩ := move_good p40 31

set_option maxRecDepth 30000 in
private theorem p42 : Good weight ⟨30,11,4321071,4328219⟩ := FourthSuffixBank.Cert.stage30 (11,4321071,4328219) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p43 : Good weight ⟨30,10,2771598,2784725⟩ := FourthSuffixBank.Cert.stage30 (10,2771598,2784725) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p44 : Good weight ⟨31,11,4327019,4340146⟩ := move_good p43 31

set_option maxRecDepth 30000 in
private theorem p45 : Good weight ⟨31,11,1796974,3888673⟩ := join_good p9 p17

set_option maxRecDepth 30000 in
private theorem p46 : Good weight ⟨31,11,1796974,4126480⟩ := join_good p45 p18

set_option maxRecDepth 30000 in
private theorem p47 : Good weight ⟨31,11,1796974,4190451⟩ := join_good p46 p20

set_option maxRecDepth 30000 in
private theorem p48 : Good weight ⟨31,11,1796974,4194488⟩ := join_good p47 p21

set_option maxRecDepth 30000 in
private theorem p49 : Good weight ⟨31,11,1796974,4220375⟩ := join_good p48 p23

set_option maxRecDepth 30000 in
private theorem p50 : Good weight ⟨31,11,1796974,4225723⟩ := join_good p49 p24

set_option maxRecDepth 30000 in
private theorem p51 : Good weight ⟨31,11,1796974,4238266⟩ := join_good p50 p26

set_option maxRecDepth 30000 in
private theorem p52 : Good weight ⟨31,11,1796974,4239410⟩ := join_good p51 p27

set_option maxRecDepth 30000 in
private theorem p53 : Good weight ⟨31,11,1796974,4256842⟩ := join_good p52 p29

set_option maxRecDepth 30000 in
private theorem p54 : Good weight ⟨31,11,1796974,4266855⟩ := join_good p53 p30

set_option maxRecDepth 30000 in
private theorem p55 : Good weight ⟨31,11,1796974,4276124⟩ := join_good p54 p32

set_option maxRecDepth 30000 in
private theorem p56 : Good weight ⟨31,11,1796974,4277463⟩ := join_good p55 p33

set_option maxRecDepth 30000 in
private theorem p57 : Good weight ⟨31,11,1796974,4283855⟩ := join_good p56 p35

set_option maxRecDepth 30000 in
private theorem p58 : Good weight ⟨31,11,1796974,4285016⟩ := join_good p57 p36

set_option maxRecDepth 30000 in
private theorem p59 : Good weight ⟨31,11,1796974,4319229⟩ := join_good p58 p38

set_option maxRecDepth 30000 in
private theorem p60 : Good weight ⟨31,11,1796974,4321069⟩ := join_good p59 p39

set_option maxRecDepth 30000 in
private theorem p61 : Good weight ⟨31,11,1796974,4327017⟩ := join_good p60 p41

set_option maxRecDepth 30000 in
private theorem p62 : Good weight ⟨31,11,1796974,4328219⟩ := join_good p61 p42

set_option maxRecDepth 30000 in
private theorem p63 : Good weight ⟨31,11,1796974,4340146⟩ := join_good p62 p44

set_option maxRecDepth 30000 in
private theorem p64 : Good weight ⟨32,12,3850659,6393831⟩ := move_good p63 32

set_option maxRecDepth 30000 in
private theorem p65 : Good weight ⟨32,12,1664574,6393831⟩ := join_good p11 p64

set_option maxRecDepth 30000 in
private theorem p66 : Good weight ⟨33,13,3830764,8560021⟩ := move_good p65 33

set_option maxRecDepth 30000 in
private theorem p67 : Good weight ⟨33,13,1625470,8560021⟩ := join_good p13 p66

set_option maxRecDepth 30000 in
private theorem p68 : Good weight ⟨34,14,4157025,11091576⟩ := move_good p67 34

set_option maxRecDepth 30000 in
private theorem p69 : Good weight ⟨34,14,1737921,11091576⟩ := join_good p15 p68

set_option maxRecDepth 30000 in
private theorem p70 : Good weight ⟨32,11,4322901,4386937⟩ := move_good p16 32

set_option maxRecDepth 30000 in
private theorem p71 : Good weight ⟨30,10,2795515,2875611⟩ := FourthSuffixBank.Cert.stage30 (10,2795515,2875611) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p72 : Good weight ⟨31,11,4350936,4431032⟩ := move_good p71 31

set_option maxRecDepth 30000 in
private theorem p73 : Good weight ⟨30,10,2371239,2402304⟩ := FourthSuffixBank.Cert.stage30 (10,2371239,2402304) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p74 : Good weight ⟨32,11,4424924,4455989⟩ := move_good p73 32

set_option maxRecDepth 30000 in
private theorem p75 : Good weight ⟨30,11,4431561,4433538⟩ := FourthSuffixBank.Cert.stage30 (11,4431561,4433538) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p76 : Good weight ⟨30,10,2877237,2913659⟩ := FourthSuffixBank.Cert.stage30 (10,2877237,2913659) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p77 : Good weight ⟨31,11,4432658,4469080⟩ := move_good p76 31

set_option maxRecDepth 30000 in
private theorem p78 : Good weight ⟨30,11,4467095,4470107⟩ := FourthSuffixBank.Cert.stage30 (11,4467095,4470107) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p79 : Good weight ⟨30,10,2913661,2933773⟩ := FourthSuffixBank.Cert.stage30 (10,2913661,2933773) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p80 : Good weight ⟨31,11,4469082,4489194⟩ := move_good p79 31

set_option maxRecDepth 30000 in
private theorem p81 : Good weight ⟨30,11,4487494,4489731⟩ := FourthSuffixBank.Cert.stage30 (11,4487494,4489731) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p82 : Good weight ⟨31,11,4431561,4469080⟩ := join_good p75 p77

set_option maxRecDepth 30000 in
private theorem p83 : Good weight ⟨31,11,4431561,4470107⟩ := join_good p82 p78

set_option maxRecDepth 30000 in
private theorem p84 : Good weight ⟨31,11,4431561,4489194⟩ := join_good p83 p80

set_option maxRecDepth 30000 in
private theorem p85 : Good weight ⟨31,11,4431561,4489731⟩ := join_good p84 p81

set_option maxRecDepth 30000 in
private theorem p86 : Good weight ⟨30,10,2402306,2442279⟩ := FourthSuffixBank.Cert.stage30 (10,2402306,2442279) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p87 : Good weight ⟨32,11,4455991,4495964⟩ := move_good p86 32

set_option maxRecDepth 30000 in
private theorem p88 : Good weight ⟨30,11,4489733,4492842⟩ := FourthSuffixBank.Cert.stage30 (11,4489733,4492842) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p89 : Good weight ⟨30,10,2936697,2941869⟩ := FourthSuffixBank.Cert.stage30 (10,2936697,2941869) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p90 : Good weight ⟨31,11,4492118,4497290⟩ := move_good p89 31

set_option maxRecDepth 30000 in
private theorem p91 : Good weight ⟨31,11,4489733,4497290⟩ := join_good p88 p90

set_option maxRecDepth 30000 in
private theorem p92 : Good weight ⟨30,10,2442281,2481776⟩ := FourthSuffixBank.Cert.stage30 (10,2442281,2481776) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p93 : Good weight ⟨32,11,4495966,4535461⟩ := move_good p92 32

set_option maxRecDepth 30000 in
private theorem p94 : Good weight ⟨30,10,2965726,2998640⟩ := FourthSuffixBank.Cert.stage30 (10,2965726,2998640) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p95 : Good weight ⟨31,11,4521147,4554061⟩ := move_good p94 31

set_option maxRecDepth 30000 in
private theorem p96 : Good weight ⟨32,11,4538801,4688715⟩ := move_good p19 32

set_option maxRecDepth 30000 in
private theorem p97 : Good weight ⟨30,10,3121444,3144396⟩ := FourthSuffixBank.Cert.stage30 (10,3121444,3144396) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p98 : Good weight ⟨31,11,4676865,4699817⟩ := move_good p97 31

set_option maxRecDepth 30000 in
private theorem p99 : Good weight ⟨32,11,4688717,4718639⟩ := move_good p22 32

set_option maxRecDepth 30000 in
private theorem p100 : Good weight ⟨32,11,1796974,4386937⟩ := join_good p63 p70

set_option maxRecDepth 30000 in
private theorem p101 : Good weight ⟨32,11,1796974,4431032⟩ := join_good p100 p72

set_option maxRecDepth 30000 in
private theorem p102 : Good weight ⟨32,11,1796974,4455989⟩ := join_good p101 p74

set_option maxRecDepth 30000 in
private theorem p103 : Good weight ⟨32,11,1796974,4489731⟩ := join_good p102 p85

set_option maxRecDepth 30000 in
private theorem p104 : Good weight ⟨32,11,1796974,4495964⟩ := join_good p103 p87

set_option maxRecDepth 30000 in
private theorem p105 : Good weight ⟨32,11,1796974,4497290⟩ := join_good p104 p91

set_option maxRecDepth 30000 in
private theorem p106 : Good weight ⟨32,11,1796974,4535461⟩ := join_good p105 p93

set_option maxRecDepth 30000 in
private theorem p107 : Good weight ⟨32,11,1796974,4554061⟩ := join_good p106 p95

set_option maxRecDepth 30000 in
private theorem p108 : Good weight ⟨32,11,1796974,4688715⟩ := join_good p107 p96

set_option maxRecDepth 30000 in
private theorem p109 : Good weight ⟨32,11,1796974,4699817⟩ := join_good p108 p98

set_option maxRecDepth 30000 in
private theorem p110 : Good weight ⟨32,11,1796974,4718639⟩ := join_good p109 p99

set_option maxRecDepth 30000 in
private theorem p111 : Good weight ⟨33,12,3963164,6884829⟩ := move_good p110 33

set_option maxRecDepth 30000 in
private theorem p112 : Good weight ⟨33,12,1664574,6884829⟩ := join_good p65 p111

set_option maxRecDepth 30000 in
private theorem p113 : Good weight ⟨34,13,4196129,9416384⟩ := move_good p112 34

set_option maxRecDepth 30000 in
private theorem p114 : Good weight ⟨34,13,1625470,9416384⟩ := join_good p67 p113

set_option maxRecDepth 30000 in
private theorem p115 : Good weight ⟨35,14,4566769,12357683⟩ := move_good p114 35

set_option maxRecDepth 30000 in
private theorem p116 : Good weight ⟨35,14,1737921,12357683⟩ := join_good p69 p115

set_option maxRecDepth 30000 in
private theorem p117 : Good weight ⟨33,11,4651306,4801220⟩ := move_good p19 33

set_option maxRecDepth 30000 in
private theorem p118 : Good weight ⟨30,10,3219903,3227443⟩ := FourthSuffixBank.Cert.stage30 (10,3219903,3227443) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p119 : Good weight ⟨31,11,4775324,4782864⟩ := move_good p118 31

set_option maxRecDepth 30000 in
private theorem p120 : Good weight ⟨32,11,4782121,4817493⟩ := move_good p37 32

set_option maxRecDepth 30000 in
private theorem p121 : Good weight ⟨32,11,4775324,4817493⟩ := join_good p119 p120

set_option maxRecDepth 30000 in
private theorem p122 : Good weight ⟨33,11,4801222,4831144⟩ := move_good p22 33

set_option maxRecDepth 30000 in
private theorem p123 : Good weight ⟨30,10,3262696,3270942⟩ := FourthSuffixBank.Cert.stage30 (10,3262696,3270942) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p124 : Good weight ⟨31,11,4818117,4826363⟩ := move_good p123 31

set_option maxRecDepth 30000 in
private theorem p125 : Good weight ⟨32,11,4825283,4838410⟩ := move_good p43 32

set_option maxRecDepth 30000 in
private theorem p126 : Good weight ⟨30,10,3278856,3291491⟩ := FourthSuffixBank.Cert.stage30 (10,3278856,3291491) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p127 : Good weight ⟨31,11,4834277,4846912⟩ := move_good p126 31

set_option maxRecDepth 30000 in
private theorem p128 : Good weight ⟨32,11,4818117,4838410⟩ := join_good p124 p125

set_option maxRecDepth 30000 in
private theorem p129 : Good weight ⟨32,11,4818117,4846912⟩ := join_good p128 p127

set_option maxRecDepth 30000 in
private theorem p130 : Good weight ⟨33,11,4832254,4849035⟩ := move_good p25 33

set_option maxRecDepth 30000 in
private theorem p131 : Good weight ⟨33,11,1796974,4801220⟩ := join_good p110 p117

set_option maxRecDepth 30000 in
private theorem p132 : Good weight ⟨33,11,1796974,4817493⟩ := join_good p131 p121

set_option maxRecDepth 30000 in
private theorem p133 : Good weight ⟨33,11,1796974,4831144⟩ := join_good p132 p122

set_option maxRecDepth 30000 in
private theorem p134 : Good weight ⟨33,11,1796974,4846912⟩ := join_good p133 p129

set_option maxRecDepth 30000 in
private theorem p135 : Good weight ⟨33,11,1796974,4849035⟩ := join_good p134 p130

set_option maxRecDepth 30000 in
private theorem p136 : Good weight ⟨34,12,4328529,7380590⟩ := move_good p135 34

set_option maxRecDepth 30000 in
private theorem p137 : Good weight ⟨34,12,1664574,7380590⟩ := join_good p112 p136

set_option maxRecDepth 30000 in
private theorem p138 : Good weight ⟨35,13,4605873,10321889⟩ := move_good p137 35

set_option maxRecDepth 30000 in
private theorem p139 : Good weight ⟨35,13,1625470,10321889⟩ := join_good p114 p138

set_option maxRecDepth 30000 in
private theorem p140 : Good weight ⟨36,14,4866288,13562707⟩ := move_good p139 36

set_option maxRecDepth 30000 in
private theorem p141 : Good weight ⟨36,14,1737921,13562707⟩ := join_good p116 p140

set_option maxRecDepth 30000 in
private theorem p142 : Good weight ⟨34,11,4800771,4864807⟩ := move_good p16 34

set_option maxRecDepth 30000 in
private theorem p143 : Good weight ⟨33,11,4849037,4867611⟩ := move_good p28 33

set_option maxRecDepth 30000 in
private theorem p144 : Good weight ⟨32,11,4849200,4929296⟩ := move_good p71 32

set_option maxRecDepth 30000 in
private theorem p145 : Good weight ⟨30,10,3369916,3380558⟩ := FourthSuffixBank.Cert.stage30 (10,3369916,3380558) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p146 : Good weight ⟨31,11,4925337,4935979⟩ := move_good p145 31

set_option maxRecDepth 30000 in
private theorem p147 : Good weight ⟨32,11,4930922,4967344⟩ := move_good p76 32

set_option maxRecDepth 30000 in
private theorem p148 : Good weight ⟨32,11,4849200,4935979⟩ := join_good p144 p146

set_option maxRecDepth 30000 in
private theorem p149 : Good weight ⟨32,11,4849200,4967344⟩ := join_good p148 p147

set_option maxRecDepth 30000 in
private theorem p150 : Good weight ⟨33,11,4961705,5041801⟩ := move_good p71 33

set_option maxRecDepth 30000 in
private theorem p151 : Good weight ⟨32,11,5019411,5052325⟩ := move_good p94 32

set_option maxRecDepth 30000 in
private theorem p152 : Good weight ⟨33,11,5043427,5079849⟩ := move_good p76 33

set_option maxRecDepth 30000 in
private theorem p153 : Good weight ⟨30,10,3018128,3030294⟩ := FourthSuffixBank.Cert.stage30 (10,3018128,3030294) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p154 : Good weight ⟨32,11,5071813,5083979⟩ := move_good p153 32

set_option maxRecDepth 30000 in
private theorem p155 : Good weight ⟨33,11,5079851,5099963⟩ := move_good p79 33

set_option maxRecDepth 30000 in
private theorem p156 : Good weight ⟨30,10,3030296,3053669⟩ := FourthSuffixBank.Cert.stage30 (10,3030296,3053669) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p157 : Good weight ⟨32,11,5083981,5107354⟩ := move_good p156 32

set_option maxRecDepth 30000 in
private theorem p158 : Good weight ⟨33,11,4849037,4967344⟩ := join_good p143 p149

set_option maxRecDepth 30000 in
private theorem p159 : Good weight ⟨33,11,4849037,5041801⟩ := join_good p158 p150

set_option maxRecDepth 30000 in
private theorem p160 : Good weight ⟨33,11,4849037,5052325⟩ := join_good p159 p151

set_option maxRecDepth 30000 in
private theorem p161 : Good weight ⟨33,11,4849037,5079849⟩ := join_good p160 p152

set_option maxRecDepth 30000 in
private theorem p162 : Good weight ⟨33,11,4849037,5083979⟩ := join_good p161 p154

set_option maxRecDepth 30000 in
private theorem p163 : Good weight ⟨33,11,4849037,5099963⟩ := join_good p162 p155

set_option maxRecDepth 30000 in
private theorem p164 : Good weight ⟨33,11,4849037,5107354⟩ := join_good p163 p157

set_option maxRecDepth 30000 in
private theorem p165 : Good weight ⟨34,11,5016671,5166585⟩ := move_good p19 34

set_option maxRecDepth 30000 in
private theorem p166 : Good weight ⟨30,10,3078144,3103268⟩ := FourthSuffixBank.Cert.stage30 (10,3078144,3103268) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p167 : Good weight ⟨32,11,5131829,5156953⟩ := move_good p166 32

set_option maxRecDepth 30000 in
private theorem p168 : Good weight ⟨33,11,5131916,5164830⟩ := move_good p94 33

set_option maxRecDepth 30000 in
private theorem p169 : Good weight ⟨30,10,3103270,3121442⟩ := FourthSuffixBank.Cert.stage30 (10,3103270,3121442) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p170 : Good weight ⟨32,11,5156955,5175127⟩ := move_good p169 32

set_option maxRecDepth 30000 in
private theorem p171 : Good weight ⟨30,10,2998642,3018126⟩ := FourthSuffixBank.Cert.stage30 (10,2998642,3018126) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p172 : Good weight ⟨33,11,5164832,5184316⟩ := move_good p171 33

set_option maxRecDepth 30000 in
private theorem p173 : Good weight ⟨32,11,5175129,5198081⟩ := move_good p97 32

set_option maxRecDepth 30000 in
private theorem p174 : Good weight ⟨33,11,5196486,5219859⟩ := move_good p156 33

set_option maxRecDepth 30000 in
private theorem p175 : Good weight ⟨33,11,5131829,5164830⟩ := join_good p167 p168

set_option maxRecDepth 30000 in
private theorem p176 : Good weight ⟨33,11,5131829,5175127⟩ := join_good p175 p170

set_option maxRecDepth 30000 in
private theorem p177 : Good weight ⟨33,11,5131829,5184316⟩ := join_good p176 p172

set_option maxRecDepth 30000 in
private theorem p178 : Good weight ⟨33,11,5131829,5198081⟩ := join_good p177 p173

set_option maxRecDepth 30000 in
private theorem p179 : Good weight ⟨33,11,5131829,5219859⟩ := join_good p178 p174

set_option maxRecDepth 30000 in
private theorem p180 : Good weight ⟨34,11,5214402,5232976⟩ := move_good p28 34

set_option maxRecDepth 30000 in
private theorem p181 : Good weight ⟨30,10,3053996,3078142⟩ := FourthSuffixBank.Cert.stage30 (10,3053996,3078142) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p182 : Good weight ⟨33,11,5220186,5244332⟩ := move_good p181 33

set_option maxRecDepth 30000 in
private theorem p183 : Good weight ⟨34,11,5232978,5252258⟩ := move_good p31 34

set_option maxRecDepth 30000 in
private theorem p184 : Good weight ⟨33,11,5244334,5269458⟩ := move_good p166 33

set_option maxRecDepth 30000 in
private theorem p185 : Good weight ⟨34,11,5259991,5295363⟩ := move_good p37 34

set_option maxRecDepth 30000 in
private theorem p186 : Good weight ⟨33,11,5287634,5310586⟩ := move_good p97 33

set_option maxRecDepth 30000 in
private theorem p187 : Good weight ⟨34,11,5303153,5316280⟩ := move_good p43 34

set_option maxRecDepth 30000 in
private theorem p188 : Good weight ⟨34,11,1796974,4864807⟩ := join_good p135 p142

set_option maxRecDepth 30000 in
private theorem p189 : Good weight ⟨34,11,1796974,5107354⟩ := join_good p188 p164

set_option maxRecDepth 30000 in
private theorem p190 : Good weight ⟨34,11,1796974,5166585⟩ := join_good p189 p165

set_option maxRecDepth 30000 in
private theorem p191 : Good weight ⟨34,11,1796974,5219859⟩ := join_good p190 p179

set_option maxRecDepth 30000 in
private theorem p192 : Good weight ⟨34,11,1796974,5232976⟩ := join_good p191 p180

set_option maxRecDepth 30000 in
private theorem p193 : Good weight ⟨34,11,1796974,5244332⟩ := join_good p192 p182

set_option maxRecDepth 30000 in
private theorem p194 : Good weight ⟨34,11,1796974,5252258⟩ := join_good p193 p183

set_option maxRecDepth 30000 in
private theorem p195 : Good weight ⟨34,11,1796974,5269458⟩ := join_good p194 p184

set_option maxRecDepth 30000 in
private theorem p196 : Good weight ⟨34,11,1796974,5295363⟩ := join_good p195 p185

set_option maxRecDepth 30000 in
private theorem p197 : Good weight ⟨34,11,1796974,5310586⟩ := join_good p196 p186

set_option maxRecDepth 30000 in
private theorem p198 : Good weight ⟨34,11,1796974,5316280⟩ := join_good p197 p187

set_option maxRecDepth 30000 in
private theorem p199 : Good weight ⟨35,12,4738273,8257579⟩ := move_good p198 35

set_option maxRecDepth 30000 in
private theorem p200 : Good weight ⟨35,12,1664574,8257579⟩ := join_good p137 p199

set_option maxRecDepth 30000 in
private theorem p201 : Good weight ⟨36,13,4905392,11498397⟩ := move_good p200 36

set_option maxRecDepth 30000 in
private theorem p202 : Good weight ⟨36,13,1625470,11498397⟩ := join_good p139 p201

set_option maxRecDepth 30000 in
private theorem p203 : Good weight ⟨37,14,5357741,15230668⟩ := move_good p202 37

set_option maxRecDepth 30000 in
private theorem p204 : Good weight ⟨37,14,1737921,15230668⟩ := join_good p141 p203

set_option maxRecDepth 30000 in
private theorem p205 : Good weight ⟨35,11,5312538,5343603⟩ := move_good p73 35

set_option maxRecDepth 30000 in
private theorem p206 : Good weight ⟨34,11,5327070,5407166⟩ := move_good p71 34

set_option maxRecDepth 30000 in
private theorem p207 : Good weight ⟨35,11,5383580,5423075⟩ := move_good p92 35

set_option maxRecDepth 30000 in
private theorem p208 : Good weight ⟨34,11,5408792,5445214⟩ := move_good p76 34

set_option maxRecDepth 30000 in
private theorem p209 : Good weight ⟨33,11,5445046,5457681⟩ := move_good p126 33

set_option maxRecDepth 30000 in
private theorem p210 : Good weight ⟨34,11,5445216,5465328⟩ := move_good p79 34

set_option maxRecDepth 30000 in
private theorem p211 : Good weight ⟨34,11,5408792,5457681⟩ := join_good p208 p209

set_option maxRecDepth 30000 in
private theorem p212 : Good weight ⟨34,11,5408792,5465328⟩ := join_good p211 p210

set_option maxRecDepth 30000 in
private theorem p213 : Good weight ⟨35,11,5426415,5576329⟩ := move_good p19 35

set_option maxRecDepth 30000 in
private theorem p214 : Good weight ⟨34,11,5561851,5585224⟩ := move_good p156 34

set_option maxRecDepth 30000 in
private theorem p215 : Good weight ⟨35,11,5576331,5606253⟩ := move_good p22 35

set_option maxRecDepth 30000 in
private theorem p216 : Good weight ⟨34,11,5585551,5609697⟩ := move_good p181 34

set_option maxRecDepth 30000 in
private theorem p217 : Good weight ⟨35,11,5607363,5624144⟩ := move_good p25 35

set_option maxRecDepth 30000 in
private theorem p218 : Good weight ⟨34,11,5609699,5634823⟩ := move_good p166 34

set_option maxRecDepth 30000 in
private theorem p219 : Good weight ⟨35,11,5624146,5642720⟩ := move_good p28 35

set_option maxRecDepth 30000 in
private theorem p220 : Good weight ⟨34,11,5634825,5652997⟩ := move_good p169 34

set_option maxRecDepth 30000 in
private theorem p221 : Good weight ⟨35,11,5642722,5662002⟩ := move_good p31 35

set_option maxRecDepth 30000 in
private theorem p222 : Good weight ⟨34,11,5652999,5675951⟩ := move_good p97 34

set_option maxRecDepth 30000 in
private theorem p223 : Good weight ⟨35,11,5669735,5705107⟩ := move_good p37 35

set_option maxRecDepth 30000 in
private theorem p224 : Good weight ⟨35,11,1796974,5343603⟩ := join_good p198 p205

set_option maxRecDepth 30000 in
private theorem p225 : Good weight ⟨35,11,1796974,5407166⟩ := join_good p224 p206

set_option maxRecDepth 30000 in
private theorem p226 : Good weight ⟨35,11,1796974,5423075⟩ := join_good p225 p207

set_option maxRecDepth 30000 in
private theorem p227 : Good weight ⟨35,11,1796974,5465328⟩ := join_good p226 p212

set_option maxRecDepth 30000 in
private theorem p228 : Good weight ⟨35,11,1796974,5576329⟩ := join_good p227 p213

set_option maxRecDepth 30000 in
private theorem p229 : Good weight ⟨35,11,1796974,5585224⟩ := join_good p228 p214

set_option maxRecDepth 30000 in
private theorem p230 : Good weight ⟨35,11,1796974,5606253⟩ := join_good p229 p215

set_option maxRecDepth 30000 in
private theorem p231 : Good weight ⟨35,11,1796974,5609697⟩ := join_good p230 p216

set_option maxRecDepth 30000 in
private theorem p232 : Good weight ⟨35,11,1796974,5624144⟩ := join_good p231 p217

set_option maxRecDepth 30000 in
private theorem p233 : Good weight ⟨35,11,1796974,5634823⟩ := join_good p232 p218

set_option maxRecDepth 30000 in
private theorem p234 : Good weight ⟨35,11,1796974,5642720⟩ := join_good p233 p219

set_option maxRecDepth 30000 in
private theorem p235 : Good weight ⟨35,11,1796974,5652997⟩ := join_good p234 p220

set_option maxRecDepth 30000 in
private theorem p236 : Good weight ⟨35,11,1796974,5662002⟩ := join_good p235 p221

set_option maxRecDepth 30000 in
private theorem p237 : Good weight ⟨35,11,1796974,5675951⟩ := join_good p236 p222

set_option maxRecDepth 30000 in
private theorem p238 : Good weight ⟨35,11,1796974,5705107⟩ := join_good p237 p223

set_option maxRecDepth 30000 in
private theorem p239 : Good weight ⟨36,12,5037792,8945925⟩ := move_good p238 36

set_option maxRecDepth 30000 in
private theorem p240 : Good weight ⟨36,12,1664574,8945925⟩ := join_good p200 p239

set_option maxRecDepth 30000 in
private theorem p241 : Good weight ⟨37,13,5396845,12678196⟩ := move_good p240 37

set_option maxRecDepth 30000 in
private theorem p242 : Good weight ⟨37,13,1625470,12678196⟩ := join_good p202 p241

set_option maxRecDepth 30000 in
private theorem p243 : Good weight ⟨38,14,5903077,16955803⟩ := move_good p242 38

set_option maxRecDepth 30000 in
private theorem p244 : Good weight ⟨38,14,1737921,16955803⟩ := join_good p204 p243

set_option maxRecDepth 30000 in
private theorem p245 : Good weight ⟨36,11,5683099,5722594⟩ := move_good p92 36

set_option maxRecDepth 30000 in
private theorem p246 : Good weight ⟨35,11,5712897,5726024⟩ := move_good p43 35

set_option maxRecDepth 30000 in
private theorem p247 : Good weight ⟨36,11,5725934,5875848⟩ := move_good p19 36

set_option maxRecDepth 30000 in
private theorem p248 : Good weight ⟨36,11,1796974,5722594⟩ := join_good p238 p245

set_option maxRecDepth 30000 in
private theorem p249 : Good weight ⟨36,11,1796974,5726024⟩ := join_good p248 p246

set_option maxRecDepth 30000 in
private theorem p250 : Good weight ⟨36,11,1796974,5875848⟩ := join_good p249 p247

set_option maxRecDepth 30000 in
private theorem p251 : Good weight ⟨37,12,5529245,9608119⟩ := move_good p250 37

set_option maxRecDepth 30000 in
private theorem p252 : Good weight ⟨37,12,1664574,9608119⟩ := join_good p240 p251

set_option maxRecDepth 30000 in
private theorem p253 : Good weight ⟨38,13,5942181,13885726⟩ := move_good p252 38

set_option maxRecDepth 30000 in
private theorem p254 : Good weight ⟨38,13,1625470,13885726⟩ := join_good p242 p253

set_option maxRecDepth 30000 in
private theorem p255 : Good weight ⟨39,14,6097483,18357739⟩ := move_good p254 39

set_option maxRecDepth 30000 in
private theorem p256 : Good weight ⟨39,14,1737921,18357739⟩ := join_good p244 p255

set_option maxRecDepth 30000 in
private theorem p257 : Good weight ⟨30,10,2138578,2164980⟩ := FourthSuffixBank.Cert.stage30 (10,2138578,2164980) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p258 : Good weight ⟨37,11,5870849,5897251⟩ := move_good p257 37

set_option maxRecDepth 30000 in
private theorem p259 : Good weight ⟨36,11,5875850,5905772⟩ := move_good p22 36

set_option maxRecDepth 30000 in
private theorem p260 : Good weight ⟨30,10,2164982,2176702⟩ := FourthSuffixBank.Cert.stage30 (10,2164982,2176702) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p261 : Good weight ⟨37,11,5897253,5908973⟩ := move_good p260 37

set_option maxRecDepth 30000 in
private theorem p262 : Good weight ⟨36,11,5906882,5923663⟩ := move_good p25 36

set_option maxRecDepth 30000 in
private theorem p263 : Good weight ⟨35,11,5907025,5939939⟩ := move_good p94 35

set_option maxRecDepth 30000 in
private theorem p264 : Good weight ⟨36,11,5923665,5942239⟩ := move_good p28 36

set_option maxRecDepth 30000 in
private theorem p265 : Good weight ⟨35,11,5939941,5959425⟩ := move_good p171 35

set_option maxRecDepth 30000 in
private theorem p266 : Good weight ⟨36,11,5942241,5961521⟩ := move_good p31 36

set_option maxRecDepth 30000 in
private theorem p267 : Good weight ⟨35,11,5959427,5971593⟩ := move_good p153 35

set_option maxRecDepth 30000 in
private theorem p268 : Good weight ⟨36,11,5969254,6004626⟩ := move_good p37 36

set_option maxRecDepth 30000 in
private theorem p269 : Good weight ⟨35,11,5995295,6019441⟩ := move_good p181 35

set_option maxRecDepth 30000 in
private theorem p270 : Good weight ⟨36,11,6012416,6025543⟩ := move_good p43 36

set_option maxRecDepth 30000 in
private theorem p271 : Good weight ⟨35,11,6019443,6044567⟩ := move_good p166 35

set_option maxRecDepth 30000 in
private theorem p272 : Good weight ⟨36,11,6036333,6116429⟩ := move_good p71 36

set_option maxRecDepth 30000 in
private theorem p273 : Good weight ⟨36,11,5906882,5939939⟩ := join_good p262 p263

set_option maxRecDepth 30000 in
private theorem p274 : Good weight ⟨36,11,5906882,5942239⟩ := join_good p273 p264

set_option maxRecDepth 30000 in
private theorem p275 : Good weight ⟨36,11,5906882,5959425⟩ := join_good p274 p265

set_option maxRecDepth 30000 in
private theorem p276 : Good weight ⟨36,11,5906882,5961521⟩ := join_good p275 p266

set_option maxRecDepth 30000 in
private theorem p277 : Good weight ⟨36,11,5906882,5971593⟩ := join_good p276 p267

set_option maxRecDepth 30000 in
private theorem p278 : Good weight ⟨36,11,5906882,6004626⟩ := join_good p277 p268

set_option maxRecDepth 30000 in
private theorem p279 : Good weight ⟨36,11,5906882,6019441⟩ := join_good p278 p269

set_option maxRecDepth 30000 in
private theorem p280 : Good weight ⟨36,11,5906882,6025543⟩ := join_good p279 p270

set_option maxRecDepth 30000 in
private theorem p281 : Good weight ⟨36,11,5906882,6044567⟩ := join_good p280 p271

set_option maxRecDepth 30000 in
private theorem p282 : Good weight ⟨36,11,5906882,6116429⟩ := join_good p281 p272

set_option maxRecDepth 30000 in
private theorem p283 : Good weight ⟨37,11,6103510,6134575⟩ := move_good p73 37

set_option maxRecDepth 30000 in
private theorem p284 : Good weight ⟨36,11,6118055,6154477⟩ := move_good p76 36

set_option maxRecDepth 30000 in
private theorem p285 : Good weight ⟨37,11,6134577,6174550⟩ := move_good p86 37

set_option maxRecDepth 30000 in
private theorem p286 : Good weight ⟨36,11,6154479,6174591⟩ := move_good p79 36

set_option maxRecDepth 30000 in
private theorem p287 : Good weight ⟨37,11,6174552,6214047⟩ := move_good p92 37

set_option maxRecDepth 30000 in
private theorem p288 : Good weight ⟨36,11,6206544,6239458⟩ := move_good p94 36

set_option maxRecDepth 30000 in
private theorem p289 : Good weight ⟨37,11,6217387,6367301⟩ := move_good p19 37

set_option maxRecDepth 30000 in
private theorem p290 : Good weight ⟨36,11,6362262,6385214⟩ := move_good p97 36

set_option maxRecDepth 30000 in
private theorem p291 : Good weight ⟨37,11,6367303,6397225⟩ := move_good p22 37

set_option maxRecDepth 30000 in
private theorem p292 : Good weight ⟨37,11,1796974,5897251⟩ := join_good p250 p258

set_option maxRecDepth 30000 in
private theorem p293 : Good weight ⟨37,11,1796974,5905772⟩ := join_good p292 p259

set_option maxRecDepth 30000 in
private theorem p294 : Good weight ⟨37,11,1796974,5908973⟩ := join_good p293 p261

set_option maxRecDepth 30000 in
private theorem p295 : Good weight ⟨37,11,1796974,6116429⟩ := join_good p294 p282

set_option maxRecDepth 30000 in
private theorem p296 : Good weight ⟨37,11,1796974,6134575⟩ := join_good p295 p283

set_option maxRecDepth 30000 in
private theorem p297 : Good weight ⟨37,11,1796974,6154477⟩ := join_good p296 p284

set_option maxRecDepth 30000 in
private theorem p298 : Good weight ⟨37,11,1796974,6174550⟩ := join_good p297 p285

set_option maxRecDepth 30000 in
private theorem p299 : Good weight ⟨37,11,1796974,6174591⟩ := join_good p298 p286

set_option maxRecDepth 30000 in
private theorem p300 : Good weight ⟨37,11,1796974,6214047⟩ := join_good p299 p287

set_option maxRecDepth 30000 in
private theorem p301 : Good weight ⟨37,11,1796974,6239458⟩ := join_good p300 p288

set_option maxRecDepth 30000 in
private theorem p302 : Good weight ⟨37,11,1796974,6367301⟩ := join_good p301 p289

set_option maxRecDepth 30000 in
private theorem p303 : Good weight ⟨37,11,1796974,6385214⟩ := join_good p302 p290

set_option maxRecDepth 30000 in
private theorem p304 : Good weight ⟨37,11,1796974,6397225⟩ := join_good p303 p291

set_option maxRecDepth 30000 in
private theorem p305 : Good weight ⟨38,12,6074581,10674832⟩ := move_good p304 38

set_option maxRecDepth 30000 in
private theorem p306 : Good weight ⟨38,12,1664574,10674832⟩ := join_good p252 p305

set_option maxRecDepth 30000 in
private theorem p307 : Good weight ⟨39,13,6136587,15146845⟩ := move_good p306 39

set_option maxRecDepth 30000 in
private theorem p308 : Good weight ⟨39,13,1625470,15146845⟩ := join_good p254 p307

set_option maxRecDepth 30000 in
private theorem p309 : Good weight ⟨40,14,7170734,20692109⟩ := move_good p308 40

set_option maxRecDepth 30000 in
private theorem p310 : Good weight ⟨40,14,1737921,20692109⟩ := join_good p256 p309

set_option maxRecDepth 30000 in
private theorem p311 : Good weight ⟨30,10,2094317,2138576⟩ := FourthSuffixBank.Cert.stage30 (10,2094317,2138576) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p312 : Good weight ⟨38,11,6371924,6416183⟩ := move_good p311 38

set_option maxRecDepth 30000 in
private theorem p313 : Good weight ⟨37,11,6415118,6433692⟩ := move_good p28 37

set_option maxRecDepth 30000 in
private theorem p314 : Good weight ⟨38,11,6416185,6442587⟩ := move_good p257 38

set_option maxRecDepth 30000 in
private theorem p315 : Good weight ⟨37,11,6433694,6452974⟩ := move_good p31 37

set_option maxRecDepth 30000 in
private theorem p316 : Good weight ⟨38,11,6442589,6454309⟩ := move_good p260 38

set_option maxRecDepth 30000 in
private theorem p317 : Good weight ⟨38,11,1796974,6416183⟩ := join_good p304 p312

set_option maxRecDepth 30000 in
private theorem p318 : Good weight ⟨38,11,1796974,6433692⟩ := join_good p317 p313

set_option maxRecDepth 30000 in
private theorem p319 : Good weight ⟨38,11,1796974,6442587⟩ := join_good p318 p314

set_option maxRecDepth 30000 in
private theorem p320 : Good weight ⟨38,11,1796974,6452974⟩ := join_good p319 p315

set_option maxRecDepth 30000 in
private theorem p321 : Good weight ⟨38,11,1796974,6454309⟩ := join_good p320 p316

set_option maxRecDepth 30000 in
private theorem p322 : Good weight ⟨39,12,6268987,10926322⟩ := move_good p321 39

set_option maxRecDepth 30000 in
private theorem p323 : Good weight ⟨37,11,6645932,6666044⟩ := move_good p79 37

set_option maxRecDepth 30000 in
private theorem p324 : Good weight ⟨38,12,10923539,10943651⟩ := move_good p323 38

set_option maxRecDepth 30000 in
private theorem p325 : Good weight ⟨30,10,2176704,2219371⟩ := FourthSuffixBank.Cert.stage30 (10,2176704,2219371) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p326 : Good weight ⟨38,11,6454311,6496978⟩ := move_good p325 38

set_option maxRecDepth 30000 in
private theorem p327 : Good weight ⟨39,12,10926324,10968991⟩ := move_good p326 39

set_option maxRecDepth 30000 in
private theorem p328 : Good weight ⟨39,12,1664574,10926322⟩ := join_good p306 p322

set_option maxRecDepth 30000 in
private theorem p329 : Good weight ⟨39,12,1664574,10943651⟩ := join_good p328 p324

set_option maxRecDepth 30000 in
private theorem p330 : Good weight ⟨39,12,1664574,10968991⟩ := join_good p329 p327

set_option maxRecDepth 30000 in
private theorem p331 : Good weight ⟨40,13,7209838,16514255⟩ := move_good p330 40

set_option maxRecDepth 30000 in
private theorem p332 : Good weight ⟨40,13,1625470,16514255⟩ := join_good p308 p331

set_option maxRecDepth 30000 in
private theorem p333 : Good weight ⟨41,14,7406670,22295455⟩ := move_good p332 41

set_option maxRecDepth 30000 in
private theorem p334 : Good weight ⟨41,14,1737921,22295455⟩ := join_good p310 p333

set_option maxRecDepth 30000 in
private theorem p335 : Good weight ⟨30,10,1967521,2020662⟩ := FourthSuffixBank.Cert.stage30 (10,1967521,2020662) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p336 : Good weight ⟨39,11,6439534,6492675⟩ := move_good p335 39

set_option maxRecDepth 30000 in
private theorem p337 : Good weight ⟨30,10,2020664,2052045⟩ := FourthSuffixBank.Cert.stage30 (10,2020664,2052045) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p338 : Good weight ⟨39,11,6492677,6524058⟩ := move_good p337 39

set_option maxRecDepth 30000 in
private theorem p339 : Good weight ⟨30,10,2219373,2248735⟩ := FourthSuffixBank.Cert.stage30 (10,2219373,2248735) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p340 : Good weight ⟨38,11,6496980,6526342⟩ := move_good p339 38

set_option maxRecDepth 30000 in
private theorem p341 : Good weight ⟨36,11,6519674,6532309⟩ := move_good p126 36

set_option maxRecDepth 30000 in
private theorem p342 : Good weight ⟨37,11,6527786,6607882⟩ := move_good p71 37

set_option maxRecDepth 30000 in
private theorem p343 : Good weight ⟨37,11,6519674,6607882⟩ := join_good p341 p342

set_option maxRecDepth 30000 in
private theorem p344 : Good weight ⟨38,11,6546823,6610859⟩ := move_good p16 38

set_option maxRecDepth 30000 in
private theorem p345 : Good weight ⟨37,11,6609508,6645930⟩ := move_good p76 37

set_option maxRecDepth 30000 in
private theorem p346 : Good weight ⟨30,10,2349110,2371237⟩ := FourthSuffixBank.Cert.stage30 (10,2349110,2371237) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p347 : Good weight ⟨38,11,6626717,6648844⟩ := move_good p346 38

set_option maxRecDepth 30000 in
private theorem p348 : Good weight ⟨38,11,6648846,6679911⟩ := move_good p73 38

set_option maxRecDepth 30000 in
private theorem p349 : Good weight ⟨38,11,6496980,6607882⟩ := join_good p340 p343

set_option maxRecDepth 30000 in
private theorem p350 : Good weight ⟨38,11,6496980,6610859⟩ := join_good p349 p344

set_option maxRecDepth 30000 in
private theorem p351 : Good weight ⟨38,11,6496980,6645930⟩ := join_good p350 p345

set_option maxRecDepth 30000 in
private theorem p352 : Good weight ⟨38,11,6496980,6648844⟩ := join_good p351 p347

set_option maxRecDepth 30000 in
private theorem p353 : Good weight ⟨38,11,6496980,6666044⟩ := join_good p352 p323

set_option maxRecDepth 30000 in
private theorem p354 : Good weight ⟨38,11,6496980,6679911⟩ := join_good p353 p348

set_option maxRecDepth 30000 in
private theorem p355 : Good weight ⟨39,11,6648717,6691384⟩ := move_good p325 39

set_option maxRecDepth 30000 in
private theorem p356 : Good weight ⟨38,11,6679913,6719886⟩ := move_good p86 38

set_option maxRecDepth 30000 in
private theorem p357 : Good weight ⟨37,11,6697997,6730911⟩ := move_good p94 37

set_option maxRecDepth 30000 in
private theorem p358 : Good weight ⟨38,11,6719888,6759383⟩ := move_good p92 38

set_option maxRecDepth 30000 in
private theorem p359 : Good weight ⟨37,11,6750399,6762565⟩ := move_good p153 37

set_option maxRecDepth 30000 in
private theorem p360 : Good weight ⟨38,11,6679913,6730911⟩ := join_good p356 p357

set_option maxRecDepth 30000 in
private theorem p361 : Good weight ⟨38,11,6679913,6759383⟩ := join_good p360 p358

set_option maxRecDepth 30000 in
private theorem p362 : Good weight ⟨38,11,6679913,6762565⟩ := join_good p361 p359

set_option maxRecDepth 30000 in
private theorem p363 : Good weight ⟨39,11,6741229,6805265⟩ := move_good p16 39

set_option maxRecDepth 30000 in
private theorem p364 : Good weight ⟨37,11,6762567,6785940⟩ := move_good p156 37

set_option maxRecDepth 30000 in
private theorem p365 : Good weight ⟨38,11,6762723,6912637⟩ := move_good p19 38

set_option maxRecDepth 30000 in
private theorem p366 : Good weight ⟨38,11,6762567,6912637⟩ := join_good p364 p365

set_option maxRecDepth 30000 in
private theorem p367 : Good weight ⟨39,11,6874319,6914292⟩ := move_good p86 39

set_option maxRecDepth 30000 in
private theorem p368 : Good weight ⟨38,11,6912639,6942561⟩ := move_good p22 38

set_option maxRecDepth 30000 in
private theorem p369 : Good weight ⟨39,11,6914294,6953789⟩ := move_good p92 39

set_option maxRecDepth 30000 in
private theorem p370 : Good weight ⟨38,11,6943671,6960452⟩ := move_good p25 38

set_option maxRecDepth 30000 in
private theorem p371 : Good weight ⟨39,11,6957129,7107043⟩ := move_good p19 39

set_option maxRecDepth 30000 in
private theorem p372 : Good weight ⟨38,11,7073122,7153218⟩ := move_good p71 38

set_option maxRecDepth 30000 in
private theorem p373 : Good weight ⟨39,11,7138077,7154858⟩ := move_good p25 39

set_option maxRecDepth 30000 in
private theorem p374 : Good weight ⟨38,11,7154844,7191266⟩ := move_good p76 38

set_option maxRecDepth 30000 in
private theorem p375 : Good weight ⟨39,11,7173436,7192716⟩ := move_good p31 39

set_option maxRecDepth 30000 in
private theorem p376 : Good weight ⟨38,11,7191268,7211380⟩ := move_good p79 38

set_option maxRecDepth 30000 in
private theorem p377 : Good weight ⟨39,11,7200449,7235821⟩ := move_good p37 39

set_option maxRecDepth 30000 in
private theorem p378 : Good weight ⟨39,11,1796974,6492675⟩ := join_good p321 p336

set_option maxRecDepth 30000 in
private theorem p379 : Good weight ⟨39,11,1796974,6496978⟩ := join_good p378 p326

set_option maxRecDepth 30000 in
private theorem p380 : Good weight ⟨39,11,1796974,6524058⟩ := join_good p379 p338

set_option maxRecDepth 30000 in
private theorem p381 : Good weight ⟨39,11,1796974,6679911⟩ := join_good p380 p354

set_option maxRecDepth 30000 in
private theorem p382 : Good weight ⟨39,11,1796974,6691384⟩ := join_good p381 p355

set_option maxRecDepth 30000 in
private theorem p383 : Good weight ⟨39,11,1796974,6762565⟩ := join_good p382 p362

set_option maxRecDepth 30000 in
private theorem p384 : Good weight ⟨39,11,1796974,6805265⟩ := join_good p383 p363

set_option maxRecDepth 30000 in
private theorem p385 : Good weight ⟨39,11,1796974,6912637⟩ := join_good p384 p366

set_option maxRecDepth 30000 in
private theorem p386 : Good weight ⟨39,11,1796974,6914292⟩ := join_good p385 p367

set_option maxRecDepth 30000 in
private theorem p387 : Good weight ⟨39,11,1796974,6942561⟩ := join_good p386 p368

set_option maxRecDepth 30000 in
private theorem p388 : Good weight ⟨39,11,1796974,6953789⟩ := join_good p387 p369

set_option maxRecDepth 30000 in
private theorem p389 : Good weight ⟨39,11,1796974,6960452⟩ := join_good p388 p370

set_option maxRecDepth 30000 in
private theorem p390 : Good weight ⟨39,11,1796974,7107043⟩ := join_good p389 p371

set_option maxRecDepth 30000 in
private theorem p391 : Good weight ⟨39,11,1796974,7153218⟩ := join_good p390 p372

set_option maxRecDepth 30000 in
private theorem p392 : Good weight ⟨39,11,1796974,7154858⟩ := join_good p391 p373

set_option maxRecDepth 30000 in
private theorem p393 : Good weight ⟨39,11,1796974,7191266⟩ := join_good p392 p374

set_option maxRecDepth 30000 in
private theorem p394 : Good weight ⟨39,11,1796974,7192716⟩ := join_good p393 p375

set_option maxRecDepth 30000 in
private theorem p395 : Good weight ⟨39,11,1796974,7211380⟩ := join_good p394 p376

set_option maxRecDepth 30000 in
private theorem p396 : Good weight ⟨39,11,1796974,7235821⟩ := join_good p395 p377

set_option maxRecDepth 30000 in
private theorem p397 : Good weight ⟨40,12,7342238,12781085⟩ := move_good p396 40

set_option maxRecDepth 30000 in
private theorem p398 : Good weight ⟨40,12,1664574,12781085⟩ := join_good p330 p397

set_option maxRecDepth 30000 in
private theorem p399 : Good weight ⟨41,13,7445774,18562285⟩ := move_good p398 41

set_option maxRecDepth 30000 in
private theorem p400 : Good weight ⟨41,13,1625470,18562285⟩ := join_good p332 p399

set_option maxRecDepth 30000 in
private theorem p401 : Good weight ⟨42,14,7901047,24837862⟩ := move_good p400 42

set_option maxRecDepth 30000 in
private theorem p402 : Good weight ⟨42,14,1737921,24837862⟩ := join_good p334 p401

set_option maxRecDepth 30000 in
private theorem p403 : Good weight ⟨41,12,7578174,13017021⟩ := move_good p396 41

set_option maxRecDepth 30000 in
private theorem p404 : Good weight ⟨39,11,7470655,7490139⟩ := move_good p171 39

set_option maxRecDepth 30000 in
private theorem p405 : Good weight ⟨40,12,13015919,13035403⟩ := move_good p404 40

set_option maxRecDepth 30000 in
private theorem p406 : Good weight ⟨30,10,1691430,1704142⟩ := FourthSuffixBank.Cert.stage30 (10,1691430,1704142) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p407 : Good weight ⟨40,11,7236694,7249406⟩ := move_good p406 40

set_option maxRecDepth 30000 in
private theorem p408 : Good weight ⟨38,11,7243333,7276247⟩ := move_good p94 38

set_option maxRecDepth 30000 in
private theorem p409 : Good weight ⟨39,11,7267528,7347624⟩ := move_good p71 39

set_option maxRecDepth 30000 in
private theorem p410 : Good weight ⟨38,11,7331603,7355749⟩ := move_good p181 38

set_option maxRecDepth 30000 in
private theorem p411 : Good weight ⟨39,11,7349250,7385672⟩ := move_good p76 39

set_option maxRecDepth 30000 in
private theorem p412 : Good weight ⟨38,11,7380877,7399049⟩ := move_good p169 38

set_option maxRecDepth 30000 in
private theorem p413 : Good weight ⟨39,11,7385674,7405786⟩ := move_good p79 39

set_option maxRecDepth 30000 in
private theorem p414 : Good weight ⟨38,11,7399051,7422003⟩ := move_good p97 38

set_option maxRecDepth 30000 in
private theorem p415 : Good weight ⟨39,11,7243333,7347624⟩ := join_good p408 p409

set_option maxRecDepth 30000 in
private theorem p416 : Good weight ⟨39,11,7243333,7355749⟩ := join_good p415 p410

set_option maxRecDepth 30000 in
private theorem p417 : Good weight ⟨39,11,7243333,7385672⟩ := join_good p416 p411

set_option maxRecDepth 30000 in
private theorem p418 : Good weight ⟨39,11,7243333,7399049⟩ := join_good p417 p412

set_option maxRecDepth 30000 in
private theorem p419 : Good weight ⟨39,11,7243333,7405786⟩ := join_good p418 p413

set_option maxRecDepth 30000 in
private theorem p420 : Good weight ⟨39,11,7243333,7422003⟩ := join_good p419 p414

set_option maxRecDepth 30000 in
private theorem p421 : Good weight ⟨40,11,7236694,7422003⟩ := join_good p407 p420

set_option maxRecDepth 30000 in
private theorem p422 : Good weight ⟨41,12,13017894,13203203⟩ := move_good p421 41

set_option maxRecDepth 30000 in
private theorem p423 : Good weight ⟨41,12,1664574,13017021⟩ := join_good p398 p403

set_option maxRecDepth 30000 in
private theorem p424 : Good weight ⟨41,12,1664574,13035403⟩ := join_good p423 p405

set_option maxRecDepth 30000 in
private theorem p425 : Good weight ⟨41,12,1664574,13203203⟩ := join_good p424 p422

set_option maxRecDepth 30000 in
private theorem p426 : Good weight ⟨42,13,7940151,19478780⟩ := move_good p425 42

set_option maxRecDepth 30000 in
private theorem p427 : Good weight ⟨42,13,1625470,19478780⟩ := join_good p400 p426

set_option maxRecDepth 30000 in
private theorem p428 : Good weight ⟨43,14,8159800,26013110⟩ := move_good p427 43

set_option maxRecDepth 30000 in
private theorem p429 : Good weight ⟨43,14,1737921,26013110⟩ := join_good p402 p428

set_option maxRecDepth 30000 in
private theorem p430 : Good weight ⟨42,12,8072551,13511398⟩ := move_good p396 42

set_option maxRecDepth 30000 in
private theorem p431 : Good weight ⟨40,11,7721968,7764635⟩ := move_good p325 40

set_option maxRecDepth 30000 in
private theorem p432 : Good weight ⟨41,12,13503168,13545835⟩ := move_good p431 41

set_option maxRecDepth 30000 in
private theorem p433 : Good weight ⟨42,12,13512271,13697580⟩ := move_good p421 42

set_option maxRecDepth 30000 in
private theorem p434 : Good weight ⟨40,11,7894374,7916501⟩ := move_good p346 40

set_option maxRecDepth 30000 in
private theorem p435 : Good weight ⟨41,12,13675574,13697701⟩ := move_good p434 41

set_option maxRecDepth 30000 in
private theorem p436 : Good weight ⟨42,12,1664574,13511398⟩ := join_good p425 p430

set_option maxRecDepth 30000 in
private theorem p437 : Good weight ⟨42,12,1664574,13545835⟩ := join_good p436 p432

set_option maxRecDepth 30000 in
private theorem p438 : Good weight ⟨42,12,1664574,13697580⟩ := join_good p437 p433

set_option maxRecDepth 30000 in
private theorem p439 : Good weight ⟨42,12,1664574,13697701⟩ := join_good p438 p435

set_option maxRecDepth 30000 in
private theorem p440 : Good weight ⟨43,13,8198904,20232031⟩ := move_good p439 43

set_option maxRecDepth 30000 in
private theorem p441 : Good weight ⟨40,11,8030380,8180294⟩ := move_good p19 40

set_option maxRecDepth 30000 in
private theorem p442 : Good weight ⟨41,12,13811580,13961494⟩ := move_good p441 41

set_option maxRecDepth 30000 in
private theorem p443 : Good weight ⟨42,13,20087157,20237071⟩ := move_good p442 42

set_option maxRecDepth 30000 in
private theorem p444 : Good weight ⟨40,11,7916503,7947568⟩ := move_good p73 40

set_option maxRecDepth 30000 in
private theorem p445 : Good weight ⟨41,12,13697703,13728768⟩ := move_good p444 41

set_option maxRecDepth 30000 in
private theorem p446 : Good weight ⟨30,10,1880990,1894420⟩ := FourthSuffixBank.Cert.stage30 (10,1880990,1894420) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p447 : Good weight ⟨40,11,7426254,7439684⟩ := move_good p446 40

set_option maxRecDepth 30000 in
private theorem p448 : Good weight ⟨39,11,7437739,7470653⟩ := move_good p94 39

set_option maxRecDepth 30000 in
private theorem p449 : Good weight ⟨40,11,7426254,7470653⟩ := join_good p447 p448

set_option maxRecDepth 30000 in
private theorem p450 : Good weight ⟨42,12,13701831,13746230⟩ := move_good p449 42

set_option maxRecDepth 30000 in
private theorem p451 : Good weight ⟨40,11,7947570,7987543⟩ := move_good p86 40

set_option maxRecDepth 30000 in
private theorem p452 : Good weight ⟨41,12,13728770,13768743⟩ := move_good p451 41

set_option maxRecDepth 30000 in
private theorem p453 : Good weight ⟨30,10,1927091,1947385⟩ := FourthSuffixBank.Cert.stage30 (10,1927091,1947385) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p454 : Good weight ⟨40,11,7472355,7492649⟩ := move_good p453 40

set_option maxRecDepth 30000 in
private theorem p455 : Good weight ⟨39,11,7490141,7502307⟩ := move_good p153 39

set_option maxRecDepth 30000 in
private theorem p456 : Good weight ⟨40,11,7470655,7492649⟩ := join_good p404 p454

set_option maxRecDepth 30000 in
private theorem p457 : Good weight ⟨40,11,7470655,7502307⟩ := join_good p456 p455

set_option maxRecDepth 30000 in
private theorem p458 : Good weight ⟨42,12,13746232,13777884⟩ := move_good p457 42

set_option maxRecDepth 30000 in
private theorem p459 : Good weight ⟨40,11,7987545,8027040⟩ := move_good p92 40

set_option maxRecDepth 30000 in
private theorem p460 : Good weight ⟨41,12,13768745,13808240⟩ := move_good p459 41

set_option maxRecDepth 30000 in
private theorem p461 : Good weight ⟨39,11,7502309,7525682⟩ := move_good p156 39

set_option maxRecDepth 30000 in
private theorem p462 : Good weight ⟨40,11,7512785,7565926⟩ := move_good p335 40

set_option maxRecDepth 30000 in
private theorem p463 : Good weight ⟨39,11,7550157,7575281⟩ := move_good p166 39

set_option maxRecDepth 30000 in
private theorem p464 : Good weight ⟨40,11,7565928,7597309⟩ := move_good p337 40

set_option maxRecDepth 30000 in
private theorem p465 : Good weight ⟨39,11,7593457,7616409⟩ := move_good p97 39

set_option maxRecDepth 30000 in
private theorem p466 : Good weight ⟨30,10,2052047,2084574⟩ := FourthSuffixBank.Cert.stage30 (10,2052047,2084574) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p467 : Good weight ⟨40,11,7597311,7629838⟩ := move_good p466 40

set_option maxRecDepth 30000 in
private theorem p468 : Good weight ⟨40,11,7502309,7565926⟩ := join_good p461 p462

set_option maxRecDepth 30000 in
private theorem p469 : Good weight ⟨40,11,7502309,7575281⟩ := join_good p468 p463

set_option maxRecDepth 30000 in
private theorem p470 : Good weight ⟨40,11,7502309,7597309⟩ := join_good p469 p464

set_option maxRecDepth 30000 in
private theorem p471 : Good weight ⟨40,11,7502309,7616409⟩ := join_good p470 p465

set_option maxRecDepth 30000 in
private theorem p472 : Good weight ⟨40,11,7502309,7629838⟩ := join_good p471 p467

set_option maxRecDepth 30000 in
private theorem p473 : Good weight ⟨42,12,13777886,13905415⟩ := move_good p472 42

set_option maxRecDepth 30000 in
private theorem p474 : Good weight ⟨40,11,7639581,7683840⟩ := move_good p311 40

set_option maxRecDepth 30000 in
private theorem p475 : Good weight ⟨30,10,1894422,1912503⟩ := FourthSuffixBank.Cert.stage30 (10,1894422,1912503) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p476 : Good weight ⟨41,11,7675622,7693703⟩ := move_good p475 41

set_option maxRecDepth 30000 in
private theorem p477 : Good weight ⟨40,11,7683842,7710244⟩ := move_good p257 40

set_option maxRecDepth 30000 in
private theorem p478 : Good weight ⟨41,11,7708291,7728585⟩ := move_good p453 41

set_option maxRecDepth 30000 in
private theorem p479 : Good weight ⟨41,11,7748721,7801862⟩ := move_good p335 41

set_option maxRecDepth 30000 in
private theorem p480 : Good weight ⟨41,11,7639581,7693703⟩ := join_good p474 p476

set_option maxRecDepth 30000 in
private theorem p481 : Good weight ⟨41,11,7639581,7710244⟩ := join_good p480 p477

set_option maxRecDepth 30000 in
private theorem p482 : Good weight ⟨41,11,7639581,7728585⟩ := join_good p481 p478

set_option maxRecDepth 30000 in
private theorem p483 : Good weight ⟨41,11,7639581,7764635⟩ := join_good p482 p431

set_option maxRecDepth 30000 in
private theorem p484 : Good weight ⟨41,11,7639581,7801862⟩ := join_good p483 p479

set_option maxRecDepth 30000 in
private theorem p485 : Good weight ⟨42,12,13915158,14077439⟩ := move_good p484 42

set_option maxRecDepth 30000 in
private theorem p486 : Good weight ⟨40,11,8273700,8309072⟩ := move_good p37 40

set_option maxRecDepth 30000 in
private theorem p487 : Good weight ⟨41,12,14054900,14090272⟩ := move_good p486 41

set_option maxRecDepth 30000 in
private theorem p488 : Good weight ⟨41,11,7801864,7833245⟩ := move_good p337 41

set_option maxRecDepth 30000 in
private theorem p489 : Good weight ⟨40,11,7814480,7878516⟩ := move_good p16 40

set_option maxRecDepth 30000 in
private theorem p490 : Good weight ⟨41,11,7875517,7919776⟩ := move_good p311 41

set_option maxRecDepth 30000 in
private theorem p491 : Good weight ⟨41,11,7946182,7957902⟩ := move_good p260 41

set_option maxRecDepth 30000 in
private theorem p492 : Good weight ⟨41,11,7957904,8000571⟩ := move_good p325 41

set_option maxRecDepth 30000 in
private theorem p493 : Good weight ⟨41,11,8000573,8029935⟩ := move_good p339 41

set_option maxRecDepth 30000 in
private theorem p494 : Good weight ⟨41,11,7801864,7878516⟩ := join_good p488 p489

set_option maxRecDepth 30000 in
private theorem p495 : Good weight ⟨41,11,7801864,7919776⟩ := join_good p494 p490

set_option maxRecDepth 30000 in
private theorem p496 : Good weight ⟨41,11,7801864,7947568⟩ := join_good p495 p444

set_option maxRecDepth 30000 in
private theorem p497 : Good weight ⟨41,11,7801864,7957902⟩ := join_good p496 p491

set_option maxRecDepth 30000 in
private theorem p498 : Good weight ⟨41,11,7801864,7987543⟩ := join_good p497 p451

set_option maxRecDepth 30000 in
private theorem p499 : Good weight ⟨41,11,7801864,8000571⟩ := join_good p498 p492

set_option maxRecDepth 30000 in
private theorem p500 : Good weight ⟨41,11,7801864,8027040⟩ := join_good p499 p459

set_option maxRecDepth 30000 in
private theorem p501 : Good weight ⟨41,11,7801864,8029935⟩ := join_good p500 p493

set_option maxRecDepth 30000 in
private theorem p502 : Good weight ⟨42,12,14077441,14305512⟩ := move_good p501 42

set_option maxRecDepth 30000 in
private theorem p503 : Good weight ⟨40,11,8510990,8543904⟩ := move_good p94 40

set_option maxRecDepth 30000 in
private theorem p504 : Good weight ⟨41,12,14292190,14325104⟩ := move_good p503 41

set_option maxRecDepth 30000 in
private theorem p505 : Good weight ⟨41,11,8152439,8183504⟩ := move_good p73 41

set_option maxRecDepth 30000 in
private theorem p506 : Good weight ⟨40,11,8180296,8210218⟩ := move_good p22 40

set_option maxRecDepth 30000 in
private theorem p507 : Good weight ⟨41,11,8183506,8223479⟩ := move_good p86 41

set_option maxRecDepth 30000 in
private theorem p508 : Good weight ⟨40,11,8211328,8228109⟩ := move_good p25 40

set_option maxRecDepth 30000 in
private theorem p509 : Good weight ⟨41,11,8223481,8262976⟩ := move_good p92 41

set_option maxRecDepth 30000 in
private theorem p510 : Good weight ⟨40,11,8246687,8265967⟩ := move_good p31 40

set_option maxRecDepth 30000 in
private theorem p511 : Good weight ⟨41,11,8030380,8183504⟩ := join_good p441 p505

set_option maxRecDepth 30000 in
private theorem p512 : Good weight ⟨41,11,8030380,8210218⟩ := join_good p511 p506

set_option maxRecDepth 30000 in
private theorem p513 : Good weight ⟨41,11,8030380,8223479⟩ := join_good p512 p507

set_option maxRecDepth 30000 in
private theorem p514 : Good weight ⟨41,11,8030380,8228109⟩ := join_good p513 p508

set_option maxRecDepth 30000 in
private theorem p515 : Good weight ⟨41,11,8030380,8262976⟩ := join_good p514 p509

set_option maxRecDepth 30000 in
private theorem p516 : Good weight ⟨41,11,8030380,8265967⟩ := join_good p515 p510

set_option maxRecDepth 30000 in
private theorem p517 : Good weight ⟨42,12,14305957,14541544⟩ := move_good p516 42

set_option maxRecDepth 30000 in
private theorem p518 : Good weight ⟨42,12,13697703,13746230⟩ := join_good p445 p450

set_option maxRecDepth 30000 in
private theorem p519 : Good weight ⟨42,12,13697703,13768743⟩ := join_good p518 p452

set_option maxRecDepth 30000 in
private theorem p520 : Good weight ⟨42,12,13697703,13777884⟩ := join_good p519 p458

set_option maxRecDepth 30000 in
private theorem p521 : Good weight ⟨42,12,13697703,13808240⟩ := join_good p520 p460

set_option maxRecDepth 30000 in
private theorem p522 : Good weight ⟨42,12,13697703,13905415⟩ := join_good p521 p473

set_option maxRecDepth 30000 in
private theorem p523 : Good weight ⟨42,12,13697703,13961494⟩ := join_good p522 p442

set_option maxRecDepth 30000 in
private theorem p524 : Good weight ⟨42,12,13697703,14077439⟩ := join_good p523 p485

set_option maxRecDepth 30000 in
private theorem p525 : Good weight ⟨42,12,13697703,14090272⟩ := join_good p524 p487

set_option maxRecDepth 30000 in
private theorem p526 : Good weight ⟨42,12,13697703,14305512⟩ := join_good p525 p502

set_option maxRecDepth 30000 in
private theorem p527 : Good weight ⟨42,12,13697703,14325104⟩ := join_good p526 p504

set_option maxRecDepth 30000 in
private theorem p528 : Good weight ⟨42,12,13697703,14541544⟩ := join_good p527 p517

set_option maxRecDepth 30000 in
private theorem p529 : Good weight ⟨43,13,20232033,21075874⟩ := move_good p528 43

set_option maxRecDepth 30000 in
private theorem p530 : Good weight ⟨43,13,1625470,20232031⟩ := join_good p427 p440

set_option maxRecDepth 30000 in
private theorem p531 : Good weight ⟨43,13,1625470,20237071⟩ := join_good p530 p443

set_option maxRecDepth 30000 in
private theorem p532 : Good weight ⟨43,13,1625470,21075874⟩ := join_good p531 p529

set_option maxRecDepth 30000 in
private theorem p533 : Good weight ⟨44,14,9884301,29334705⟩ := move_good p532 44

set_option maxRecDepth 30000 in
private theorem p534 : Good weight ⟨44,14,1737921,29334705⟩ := join_good p429 p533

set_option maxRecDepth 30000 in
private theorem p535 : Good weight ⟨43,12,8331304,13770151⟩ := move_good p396 43

set_option maxRecDepth 30000 in
private theorem p536 : Good weight ⟨30,10,1525846,1530917⟩ := FourthSuffixBank.Cert.stage30 (10,1525846,1530917) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p537 : Good weight ⟨42,11,7801423,7806494⟩ := move_good p536 42

set_option maxRecDepth 30000 in
private theorem p538 : Good weight ⟨42,11,7639581,7806494⟩ := join_good p484 p537

set_option maxRecDepth 30000 in
private theorem p539 : Good weight ⟨42,11,7639581,8029935⟩ := join_good p538 p501

set_option maxRecDepth 30000 in
private theorem p540 : Good weight ⟨43,12,14173911,14564265⟩ := move_good p539 43

set_option maxRecDepth 30000 in
private theorem p541 : Good weight ⟨41,11,8266316,8416230⟩ := move_good p19 41

set_option maxRecDepth 30000 in
private theorem p542 : Good weight ⟨40,11,8340779,8420875⟩ := move_good p71 40

set_option maxRecDepth 30000 in
private theorem p543 : Good weight ⟨41,11,8416232,8446154⟩ := move_good p22 41

set_option maxRecDepth 30000 in
private theorem p544 : Good weight ⟨40,11,8422501,8458923⟩ := move_good p76 40

set_option maxRecDepth 30000 in
private theorem p545 : Good weight ⟨41,11,8447264,8464045⟩ := move_good p25 41

set_option maxRecDepth 30000 in
private theorem p546 : Good weight ⟨40,11,8458925,8479037⟩ := move_good p79 40

set_option maxRecDepth 30000 in
private theorem p547 : Good weight ⟨41,11,8464047,8482621⟩ := move_good p28 41

set_option maxRecDepth 30000 in
private theorem p548 : Good weight ⟨41,11,8266316,8420875⟩ := join_good p541 p542

set_option maxRecDepth 30000 in
private theorem p549 : Good weight ⟨41,11,8266316,8446154⟩ := join_good p548 p543

set_option maxRecDepth 30000 in
private theorem p550 : Good weight ⟨41,11,8266316,8458923⟩ := join_good p549 p544

set_option maxRecDepth 30000 in
private theorem p551 : Good weight ⟨41,11,8266316,8464045⟩ := join_good p550 p545

set_option maxRecDepth 30000 in
private theorem p552 : Good weight ⟨41,11,8266316,8479037⟩ := join_good p551 p546

set_option maxRecDepth 30000 in
private theorem p553 : Good weight ⟨41,11,8266316,8482621⟩ := join_good p552 p547

set_option maxRecDepth 30000 in
private theorem p554 : Good weight ⟨42,12,14541893,14758198⟩ := move_good p553 42

set_option maxRecDepth 30000 in
private theorem p555 : Good weight ⟨42,11,8243098,8296239⟩ := move_good p335 42

set_option maxRecDepth 30000 in
private theorem p556 : Good weight ⟨42,11,8452281,8494948⟩ := move_good p325 42

set_option maxRecDepth 30000 in
private theorem p557 : Good weight ⟨41,11,8482623,8501903⟩ := move_good p31 41

set_option maxRecDepth 30000 in
private theorem p558 : Good weight ⟨42,11,8494950,8524312⟩ := move_good p339 42

set_option maxRecDepth 30000 in
private theorem p559 : Good weight ⟨41,11,8509636,8545008⟩ := move_good p37 41

set_option maxRecDepth 30000 in
private theorem p560 : Good weight ⟨40,11,8543906,8563390⟩ := move_good p171 40

set_option maxRecDepth 30000 in
private theorem p561 : Good weight ⟨41,11,8552798,8565925⟩ := move_good p43 41

set_option maxRecDepth 30000 in
private theorem p562 : Good weight ⟨41,11,8509636,8563390⟩ := join_good p559 p560

set_option maxRecDepth 30000 in
private theorem p563 : Good weight ⟨41,11,8509636,8565925⟩ := join_good p562 p561

set_option maxRecDepth 30000 in
private theorem p564 : Good weight ⟨42,11,8544793,8608829⟩ := move_good p16 42

set_option maxRecDepth 30000 in
private theorem p565 : Good weight ⟨40,11,8575560,8598933⟩ := move_good p156 40

set_option maxRecDepth 30000 in
private theorem p566 : Good weight ⟨41,11,8576715,8656811⟩ := move_good p71 41

set_option maxRecDepth 30000 in
private theorem p567 : Good weight ⟨40,11,8648534,8666706⟩ := move_good p169 40

set_option maxRecDepth 30000 in
private theorem p568 : Good weight ⟨41,11,8658437,8694859⟩ := move_good p76 41

set_option maxRecDepth 30000 in
private theorem p569 : Good weight ⟨41,11,8575560,8656811⟩ := join_good p565 p566

set_option maxRecDepth 30000 in
private theorem p570 : Good weight ⟨41,11,8575560,8666706⟩ := join_good p569 p567

set_option maxRecDepth 30000 in
private theorem p571 : Good weight ⟨41,11,8575560,8694859⟩ := join_good p570 p568

set_option maxRecDepth 30000 in
private theorem p572 : Good weight ⟨42,11,8677883,8717856⟩ := move_good p86 42

set_option maxRecDepth 30000 in
private theorem p573 : Good weight ⟨42,11,8030380,8296239⟩ := join_good p516 p555

set_option maxRecDepth 30000 in
private theorem p574 : Good weight ⟨42,11,8030380,8482621⟩ := join_good p573 p553

set_option maxRecDepth 30000 in
private theorem p575 : Good weight ⟨42,11,8030380,8494948⟩ := join_good p574 p556

set_option maxRecDepth 30000 in
private theorem p576 : Good weight ⟨42,11,8030380,8501903⟩ := join_good p575 p557

set_option maxRecDepth 30000 in
private theorem p577 : Good weight ⟨42,11,8030380,8524312⟩ := join_good p576 p558

set_option maxRecDepth 30000 in
private theorem p578 : Good weight ⟨42,11,8030380,8565925⟩ := join_good p577 p563

set_option maxRecDepth 30000 in
private theorem p579 : Good weight ⟨42,11,8030380,8608829⟩ := join_good p578 p564

set_option maxRecDepth 30000 in
private theorem p580 : Good weight ⟨42,11,8030380,8694859⟩ := join_good p579 p571

set_option maxRecDepth 30000 in
private theorem p581 : Good weight ⟨42,11,8030380,8717856⟩ := join_good p580 p572

set_option maxRecDepth 30000 in
private theorem p582 : Good weight ⟨43,12,14564710,15252186⟩ := move_good p581 43

set_option maxRecDepth 30000 in
private theorem p583 : Good weight ⟨43,12,1664574,13770151⟩ := join_good p439 p535

set_option maxRecDepth 30000 in
private theorem p584 : Good weight ⟨43,12,1664574,14541544⟩ := join_good p583 p528

set_option maxRecDepth 30000 in
private theorem p585 : Good weight ⟨43,12,1664574,14564265⟩ := join_good p584 p540

set_option maxRecDepth 30000 in
private theorem p586 : Good weight ⟨43,12,1664574,14758198⟩ := join_good p585 p554

set_option maxRecDepth 30000 in
private theorem p587 : Good weight ⟨43,12,1664574,15252186⟩ := join_good p586 p582

set_option maxRecDepth 30000 in
private theorem p588 : Good weight ⟨44,13,9923405,23511017⟩ := move_good p587 44

set_option maxRecDepth 30000 in
private theorem p589 : Good weight ⟨44,13,1625470,23511017⟩ := join_good p532 p588

set_option maxRecDepth 30000 in
private theorem p590 : Good weight ⟨45,14,11929526,33815073⟩ := move_good p589 45

set_option maxRecDepth 30000 in
private theorem p591 : Good weight ⟨45,14,1737921,33815073⟩ := join_good p534 p590

set_option maxRecDepth 30000 in
private theorem p592 : Good weight ⟨43,11,1796974,30358099⟩ := FourthSuffixBank.Cert.stage43 (11,1796974,30358099) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p593 : Good weight ⟨44,12,10055805,38616930⟩ := move_good p592 44

set_option maxRecDepth 30000 in
private theorem p594 : Good weight ⟨44,12,1664574,38616930⟩ := join_good p587 p593

set_option maxRecDepth 30000 in
private theorem p595 : Good weight ⟨45,13,11968630,48920986⟩ := move_good p594 45

set_option maxRecDepth 30000 in
private theorem p596 : Good weight ⟨45,13,1625470,48920986⟩ := join_good p589 p595

set_option maxRecDepth 30000 in
private theorem p597 : Good weight ⟨46,14,12688961,59984477⟩ := move_good p596 46

set_option maxRecDepth 30000 in
private theorem p598 : Good weight ⟨46,14,1737921,59984477⟩ := join_good p591 p597

set_option maxRecDepth 30000 in
private theorem p599 : Good weight ⟨44,11,1796974,34583004⟩ := FourthSuffixBank.Cert.stage44 (11,1796974,34583004) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p600 : Good weight ⟨45,12,12101030,44887060⟩ := move_good p599 45

set_option maxRecDepth 30000 in
private theorem p601 : Good weight ⟨45,12,1664574,44887060⟩ := join_good p594 p600

set_option maxRecDepth 30000 in
private theorem p602 : Good weight ⟨46,13,12728065,55950551⟩ := move_good p601 46

set_option maxRecDepth 30000 in
private theorem p603 : Good weight ⟨46,13,1625470,55950551⟩ := join_good p596 p602

set_option maxRecDepth 30000 in
private theorem p604 : Good weight ⟨47,14,13084047,67409128⟩ := move_good p603 47

set_option maxRecDepth 30000 in
private theorem p605 : Good weight ⟨47,14,1737921,67409128⟩ := join_good p598 p604

set_option maxRecDepth 30000 in
private theorem p606 : Good weight ⟨45,11,1796974,39810330⟩ := FourthSuffixBank.Cert.stage45 (11,1796974,39810330) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p607 : Good weight ⟨46,12,12860465,50873821⟩ := move_good p606 46

set_option maxRecDepth 30000 in
private theorem p608 : Good weight ⟨46,12,1664574,50873821⟩ := join_good p601 p607

set_option maxRecDepth 30000 in
private theorem p609 : Good weight ⟨47,13,13123151,62332398⟩ := move_good p608 47

set_option maxRecDepth 30000 in
private theorem p610 : Good weight ⟨47,13,1625470,62332398⟩ := join_good p603 p609

set_option maxRecDepth 30000 in
private theorem p611 : Good weight ⟨48,14,13905868,74612796⟩ := move_good p610 48

set_option maxRecDepth 30000 in
private theorem p612 : Good weight ⟨48,14,1737921,74612796⟩ := join_good p605 p611

set_option maxRecDepth 30000 in
private theorem p613 : Good weight ⟨46,11,1796974,44440981⟩ := FourthSuffixBank.Cert.stage46 (11,1796974,44440981) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p614 : Good weight ⟨47,12,13255551,55899558⟩ := move_good p613 47

set_option maxRecDepth 30000 in
private theorem p615 : Good weight ⟨47,12,1664574,55899558⟩ := join_good p608 p614

set_option maxRecDepth 30000 in
private theorem p616 : Good weight ⟨48,13,13944972,68179956⟩ := move_good p615 48

set_option maxRecDepth 30000 in
private theorem p617 : Good weight ⟨48,13,1625470,68179956⟩ := join_good p610 p616

set_option maxRecDepth 30000 in
private theorem p618 : Good weight ⟨49,14,15220506,81774992⟩ := move_good p617 49

set_option maxRecDepth 30000 in
private theorem p619 : Good weight ⟨49,14,1737921,81774992⟩ := join_good p612 p618

set_option maxRecDepth 30000 in
private theorem p620 : Good weight ⟨47,11,1796974,50498699⟩ := FourthSuffixBank.Cert.stage47 (11,1796974,50498699) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p621 : Good weight ⟨48,12,14077372,62779097⟩ := move_good p620 48

set_option maxRecDepth 30000 in
private theorem p622 : Good weight ⟨48,12,1664574,62779097⟩ := join_good p615 p621

set_option maxRecDepth 30000 in
private theorem p623 : Good weight ⟨49,13,15259610,76374133⟩ := move_good p622 49

set_option maxRecDepth 30000 in
private theorem p624 : Good weight ⟨49,13,1625470,76374133⟩ := join_good p617 p623

set_option maxRecDepth 30000 in
private theorem p625 : Good weight ⟨50,14,15681314,90429977⟩ := move_good p624 50

set_option maxRecDepth 30000 in
private theorem p626 : Good weight ⟨50,14,1737921,90429977⟩ := join_good p619 p625

set_option maxRecDepth 30000 in
private theorem p627 : Good weight ⟨48,11,1796974,56131326⟩ := FourthSuffixBank.Cert.stage48 (11,1796974,56131326) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p628 : Good weight ⟨49,12,15392010,69726362⟩ := move_good p627 49

set_option maxRecDepth 30000 in
private theorem p629 : Good weight ⟨49,12,1664574,69726362⟩ := join_good p622 p628

set_option maxRecDepth 30000 in
private theorem p630 : Good weight ⟨50,13,15720418,83782206⟩ := move_good p629 50

set_option maxRecDepth 30000 in
private theorem p631 : Good weight ⟨50,13,1625470,83782206⟩ := join_good p624 p630

set_option maxRecDepth 30000 in
private theorem p632 : Good weight ⟨51,14,18163495,100320231⟩ := move_good p631 51

set_option maxRecDepth 30000 in
private theorem p633 : Good weight ⟨51,14,1737921,100320231⟩ := join_good p626 p632

set_option maxRecDepth 30000 in
private theorem p634 : Good weight ⟨49,11,1796974,61674023⟩ := FourthSuffixBank.Cert.stage49 (11,1796974,61674023) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p635 : Good weight ⟨50,12,15852818,75729867⟩ := move_good p634 50

set_option maxRecDepth 30000 in
private theorem p636 : Good weight ⟨50,12,1664574,75729867⟩ := join_good p629 p635

set_option maxRecDepth 30000 in
private theorem p637 : Good weight ⟨51,13,18202599,92267892⟩ := move_good p636 51

set_option maxRecDepth 30000 in
private theorem p638 : Good weight ⟨51,13,1625470,92267892⟩ := join_good p631 p637

set_option maxRecDepth 30000 in
private theorem p639 : Good weight ⟨52,14,19802430,110444852⟩ := move_good p638 52

set_option maxRecDepth 30000 in
private theorem p640 : Good weight ⟨52,14,1737921,110444852⟩ := join_good p633 p639

set_option maxRecDepth 30000 in
private theorem p641 : Good weight ⟨50,11,1796974,68253019⟩ := FourthSuffixBank.Cert.stage50 (11,1796974,68253019) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p642 : Good weight ⟨51,12,18334999,84791044⟩ := move_good p641 51

set_option maxRecDepth 30000 in
private theorem p643 : Good weight ⟨51,12,1664574,84791044⟩ := join_good p636 p642

set_option maxRecDepth 30000 in
private theorem p644 : Good weight ⟨52,13,19841534,102968004⟩ := move_good p643 52

set_option maxRecDepth 30000 in
private theorem p645 : Good weight ⟨52,13,1625470,102968004⟩ := join_good p638 p644

set_option maxRecDepth 30000 in
private theorem p646 : Good weight ⟨53,14,21560264,122902798⟩ := move_good p645 53

set_option maxRecDepth 30000 in
private theorem p647 : Good weight ⟨53,14,1737921,122902798⟩ := join_good p640 p646

set_option maxRecDepth 30000 in
private theorem p648 : Good weight ⟨51,11,1796974,75850871⟩ := FourthSuffixBank.Cert.stage51 (11,1796974,75850871) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p649 : Good weight ⟨52,12,19973934,94027831⟩ := move_good p648 52

set_option maxRecDepth 30000 in
private theorem p650 : Good weight ⟨52,12,1664574,94027831⟩ := join_good p643 p649

set_option maxRecDepth 30000 in
private theorem p651 : Good weight ⟨53,13,21599368,113962625⟩ := move_good p650 53

set_option maxRecDepth 30000 in
private theorem p652 : Good weight ⟨53,13,1625470,113962625⟩ := join_good p645 p651

set_option maxRecDepth 30000 in
private theorem p653 : Good weight ⟨54,14,23442613,135779768⟩ := move_good p652 54

set_option maxRecDepth 30000 in
private theorem p654 : Good weight ⟨54,14,1737921,135779768⟩ := join_good p647 p653

set_option maxRecDepth 30000 in
private theorem p655 : Good weight ⟨52,11,1796974,82183027⟩ := FourthSuffixBank.Cert.stage52 (11,1796974,82183027) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p656 : Good weight ⟨53,12,21731768,102117821⟩ := move_good p655 53

set_option maxRecDepth 30000 in
private theorem p657 : Good weight ⟨53,12,1664574,102117821⟩ := join_good p650 p656

set_option maxRecDepth 30000 in
private theorem p658 : Good weight ⟨54,13,23481717,123934964⟩ := move_good p657 54

set_option maxRecDepth 30000 in
private theorem p659 : Good weight ⟨54,13,1625470,123934964⟩ := join_good p652 p658

set_option maxRecDepth 30000 in
private theorem p660 : Good weight ⟨55,14,24098722,146408216⟩ := move_good p659 55

set_option maxRecDepth 30000 in
private theorem p661 : Good weight ⟨55,14,1737921,146408216⟩ := join_good p654 p660

set_option maxRecDepth 30000 in
private theorem p662 : Good weight ⟨53,11,1796974,93053469⟩ := FourthSuffixBank.Cert.stage53 (11,1796974,93053469) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p663 : Good weight ⟨54,12,23614117,114870612⟩ := move_good p662 54

set_option maxRecDepth 30000 in
private theorem p664 : Good weight ⟨54,12,1664574,114870612⟩ := join_good p657 p663

set_option maxRecDepth 30000 in
private theorem p665 : Good weight ⟨55,13,24137826,137343864⟩ := move_good p664 55

set_option maxRecDepth 30000 in
private theorem p666 : Good weight ⟨55,13,1625470,137343864⟩ := join_good p659 p665

set_option maxRecDepth 30000 in
private theorem p667 : Good weight ⟨56,14,26156051,161874445⟩ := move_good p666 56

set_option maxRecDepth 30000 in
private theorem p668 : Good weight ⟨56,14,1737921,161874445⟩ := join_good p661 p667

set_option maxRecDepth 30000 in
private theorem p669 : Good weight ⟨54,11,1796974,101673064⟩ := FourthSuffixBank.Cert.stage54 (11,1796974,101673064) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p670 : Good weight ⟨55,12,24270226,124146316⟩ := move_good p669 55

set_option maxRecDepth 30000 in
private theorem p671 : Good weight ⟨55,12,1664574,124146316⟩ := join_good p664 p670

set_option maxRecDepth 30000 in
private theorem p672 : Good weight ⟨56,13,26195155,148676897⟩ := move_good p671 56

set_option maxRecDepth 30000 in
private theorem p673 : Good weight ⟨56,13,1625470,148676897⟩ := join_good p666 p672

set_option maxRecDepth 30000 in
private theorem p674 : Good weight ⟨57,14,27603968,174655395⟩ := move_good p673 57

set_option maxRecDepth 30000 in
private theorem p675 : Good weight ⟨57,14,1737921,174655395⟩ := join_good p668 p674

set_option maxRecDepth 30000 in
private theorem p676 : Good weight ⟨55,11,1796974,111416070⟩ := FourthSuffixBank.Cert.stage55 (11,1796974,111416070) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p677 : Good weight ⟨56,12,26327555,135946651⟩ := move_good p676 56

set_option maxRecDepth 30000 in
private theorem p678 : Good weight ⟨56,12,1664574,135946651⟩ := join_good p671 p677

set_option maxRecDepth 30000 in
private theorem p679 : Good weight ⟨57,13,27643072,161925149⟩ := move_good p678 57

set_option maxRecDepth 30000 in
private theorem p680 : Good weight ⟨57,13,1625470,161925149⟩ := join_good p673 p679

set_option maxRecDepth 30000 in
private theorem p681 : Good weight ⟨58,14,28351503,188651182⟩ := move_good p680 58

set_option maxRecDepth 30000 in
private theorem p682 : Good weight ⟨58,14,1737921,188651182⟩ := join_good p675 p681

set_option maxRecDepth 30000 in
private theorem p683 : Good weight ⟨56,11,1796974,120291651⟩ := FourthSuffixBank.Cert.stage56 (11,1796974,120291651) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p684 : Good weight ⟨57,12,27775472,146270149⟩ := move_good p683 57

set_option maxRecDepth 30000 in
private theorem p685 : Good weight ⟨57,12,1664574,146270149⟩ := join_good p678 p684

set_option maxRecDepth 30000 in
private theorem p686 : Good weight ⟨58,13,28390607,172996182⟩ := move_good p685 58

set_option maxRecDepth 30000 in
private theorem p687 : Good weight ⟨58,13,1625470,172996182⟩ := join_good p680 p686

set_option maxRecDepth 30000 in
private theorem p688 : Good weight ⟨59,14,32334015,203704727⟩ := move_good p687 59

set_option maxRecDepth 30000 in
private theorem p689 : Good weight ⟨59,14,1737921,203704727⟩ := join_good p682 p688

set_option maxRecDepth 30000 in
private theorem p690 : Good weight ⟨57,11,1796974,132000894⟩ := FourthSuffixBank.Cert.stage57 (11,1796974,132000894) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p691 : Good weight ⟨58,12,28523007,158726927⟩ := move_good p690 58

set_option maxRecDepth 30000 in
private theorem p692 : Good weight ⟨58,12,1664574,158726927⟩ := join_good p685 p691

set_option maxRecDepth 30000 in
private theorem p693 : Good weight ⟨59,13,32373119,189435472⟩ := move_good p692 59

set_option maxRecDepth 30000 in
private theorem p694 : Good weight ⟨59,13,1625470,189435472⟩ := join_good p687 p693

set_option maxRecDepth 30000 in
private theorem p695 : Good weight ⟨60,14,38637445,226447447⟩ := move_good p694 60

set_option maxRecDepth 30000 in
private theorem p696 : Good weight ⟨60,14,1737921,226447447⟩ := join_good p689 p695

set_option maxRecDepth 30000 in
private theorem p697 : Good weight ⟨58,11,1796974,142523112⟩ := FourthSuffixBank.Cert.stage58 (11,1796974,142523112) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p698 : Good weight ⟨59,12,32505519,173231657⟩ := move_good p697 59

set_option maxRecDepth 30000 in
private theorem p699 : Good weight ⟨59,12,1664574,173231657⟩ := join_good p692 p698

set_option maxRecDepth 30000 in
private theorem p700 : Good weight ⟨60,13,38676549,210243632⟩ := move_good p699 60

set_option maxRecDepth 30000 in
private theorem p701 : Good weight ⟨60,13,1625470,210243632⟩ := join_good p694 p700

set_option maxRecDepth 30000 in
private theorem p702 : Good weight ⟨61,14,40604436,249222598⟩ := move_good p701 61

set_option maxRecDepth 30000 in
private theorem p703 : Good weight ⟨61,14,1737921,249222598⟩ := join_good p696 p702

set_option maxRecDepth 30000 in
private theorem p704 : Good weight ⟨59,11,1796974,153957533⟩ := FourthSuffixBank.Cert.stage59 (11,1796974,153957533) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p705 : Good weight ⟨60,12,38808949,190969508⟩ := move_good p704 60

set_option maxRecDepth 30000 in
private theorem p706 : Good weight ⟨60,12,1664574,190969508⟩ := join_good p699 p705

set_option maxRecDepth 30000 in
private theorem p707 : Good weight ⟨61,13,40643540,229948474⟩ := move_good p706 61

set_option maxRecDepth 30000 in
private theorem p708 : Good weight ⟨61,13,1625470,229948474⟩ := join_good p701 p707

set_option maxRecDepth 30000 in
private theorem p709 : Good weight ⟨62,14,41616824,269939828⟩ := move_good p708 62

set_option maxRecDepth 30000 in
private theorem p710 : Good weight ⟨62,14,1737921,269939828⟩ := join_good p703 p709

set_option maxRecDepth 30000 in
private theorem p711 : Good weight ⟨60,11,1796974,171888318⟩ := FourthSuffixBank.Cert.stage60 (11,1796974,171888318) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p712 : Good weight ⟨61,12,40775940,210867284⟩ := move_good p711 61

set_option maxRecDepth 30000 in
private theorem p713 : Good weight ⟨61,12,1664574,210867284⟩ := join_good p706 p712

set_option maxRecDepth 30000 in
private theorem p714 : Good weight ⟨62,13,41655928,250858638⟩ := move_good p713 62

set_option maxRecDepth 30000 in
private theorem p715 : Good weight ⟨62,13,1625470,250858638⟩ := join_good p708 p714

set_option maxRecDepth 30000 in
private theorem p716 : Good weight ⟨63,14,43700633,292933801⟩ := move_good p715 63

set_option maxRecDepth 30000 in
private theorem p717 : Good weight ⟨63,14,1737921,292933801⟩ := join_good p710 p716

set_option maxRecDepth 30000 in
private theorem p718 : Good weight ⟨61,11,1796974,186235927⟩ := FourthSuffixBank.Cert.stage61 (11,1796974,186235927) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p719 : Good weight ⟨62,12,41788328,226227281⟩ := move_good p718 62

set_option maxRecDepth 30000 in
private theorem p720 : Good weight ⟨62,12,1664574,226227281⟩ := join_good p713 p719

set_option maxRecDepth 30000 in
private theorem p721 : Good weight ⟨63,13,43739737,268302444⟩ := move_good p720 63

set_option maxRecDepth 30000 in
private theorem p722 : Good weight ⟨63,13,1625470,268302444⟩ := join_good p715 p721

set_option maxRecDepth 30000 in
private theorem p723 : Good weight ⟨64,14,51640523,318317497⟩ := move_good p722 64

set_option maxRecDepth 30000 in
private theorem p724 : Good weight ⟨64,14,1737921,318317497⟩ := join_good p717 p723

set_option maxRecDepth 30000 in
private theorem p725 : Good weight ⟨62,11,1796974,202931593⟩ := FourthSuffixBank.Cert.stage62 (11,1796974,202931593) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p726 : Good weight ⟨63,12,43872137,245006756⟩ := move_good p725 63

set_option maxRecDepth 30000 in
private theorem p727 : Good weight ⟨63,12,1664574,245006756⟩ := join_good p720 p726

set_option maxRecDepth 30000 in
private theorem p728 : Good weight ⟨64,13,51679627,295021809⟩ := move_good p727 64

set_option maxRecDepth 30000 in
private theorem p729 : Good weight ⟨64,13,1625470,295021809⟩ := join_good p722 p728

set_option maxRecDepth 30000 in
private theorem p730 : Good weight ⟨65,14,55366794,348763133⟩ := move_good p729 65

set_option maxRecDepth 30000 in
private theorem p731 : Good weight ⟨65,14,1737921,348763133⟩ := join_good p724 p730

set_option maxRecDepth 30000 in
private theorem p732 : Good weight ⟨63,11,1796974,220000000⟩ := FourthSuffixBank.Cert.stage63 (11,1796974,220000000) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p733 : Good weight ⟨64,12,51812027,270015053⟩ := move_good p732 64

set_option maxRecDepth 30000 in
private theorem p734 : Good weight ⟨64,12,1664574,270015053⟩ := join_good p727 p733

set_option maxRecDepth 30000 in
private theorem p735 : Good weight ⟨65,13,55405898,323756377⟩ := move_good p734 65

set_option maxRecDepth 30000 in
private theorem p736 : Good weight ⟨65,13,1625470,323756377⟩ := join_good p729 p735

set_option maxRecDepth 30000 in
private theorem p737 : Good weight ⟨66,14,62035167,384166074⟩ := move_good p736 66

set_option maxRecDepth 30000 in
private theorem p738 : Good weight ⟨66,14,1737921,384166074⟩ := join_good p731 p737

set_option maxRecDepth 30000 in
private theorem p739 : Good weight ⟨63,10,2094317,185392425⟩ := FourthSuffixBank.Cert.stage63 (10,2094317,185392425) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p740 : Good weight ⟨64,11,52109370,235407478⟩ := move_good p739 64

set_option maxRecDepth 30000 in
private theorem p741 : Good weight ⟨64,11,1796974,235407478⟩ := join_good p732 p740

set_option maxRecDepth 30000 in
private theorem p742 : Good weight ⟨65,12,55538298,289148802⟩ := move_good p741 65

set_option maxRecDepth 30000 in
private theorem p743 : Good weight ⟨65,12,1664574,289148802⟩ := join_good p734 p742

set_option maxRecDepth 30000 in
private theorem p744 : Good weight ⟨66,13,62074271,349558499⟩ := move_good p743 66

set_option maxRecDepth 30000 in
private theorem p745 : Good weight ⟨66,13,1625470,349558499⟩ := join_good p736 p744

set_option maxRecDepth 30000 in
private theorem p746 : Good weight ⟨67,14,63439985,411373014⟩ := move_good p745 67

set_option maxRecDepth 30000 in
private theorem p747 : Good weight ⟨67,14,1737921,411373014⟩ := join_good p738 p746

set_option maxRecDepth 30000 in
private theorem p748 : Good weight ⟨64,10,2094317,205484133⟩ := FourthSuffixBank.Cert.stage64 (10,2094317,205484133) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p749 : Good weight ⟨65,11,55835641,259225457⟩ := move_good p748 65

set_option maxRecDepth 30000 in
private theorem p750 : Good weight ⟨65,11,1796974,259225457⟩ := join_good p741 p749

set_option maxRecDepth 30000 in
private theorem p751 : Good weight ⟨66,12,62206671,319635154⟩ := move_good p750 66

set_option maxRecDepth 30000 in
private theorem p752 : Good weight ⟨66,12,1664574,319635154⟩ := join_good p743 p751

set_option maxRecDepth 30000 in
private theorem p753 : Good weight ⟨67,13,63479089,381449669⟩ := move_good p752 67

set_option maxRecDepth 30000 in
private theorem p754 : Good weight ⟨67,13,1625470,381449669⟩ := join_good p745 p753

set_option maxRecDepth 30000 in
private theorem p755 : Good weight ⟨68,14,66322982,446147181⟩ := move_good p754 68

set_option maxRecDepth 30000 in
private theorem p756 : Good weight ⟨68,14,1737921,446147181⟩ := join_good p747 p755

set_option maxRecDepth 30000 in
private theorem p757 : Good weight ⟨65,10,2094317,220000000⟩ := FourthSuffixBank.Cert.stage65 (10,2094317,220000000) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p758 : Good weight ⟨64,9,4125174,166658874⟩ := FourthSuffixBank.Cert.stage64 (9,4125174,166658874) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p759 : Good weight ⟨65,10,57866498,220400198⟩ := move_good p758 65

set_option maxRecDepth 30000 in
private theorem p760 : Good weight ⟨65,10,2094317,220400198⟩ := join_good p757 p759

set_option maxRecDepth 30000 in
private theorem p761 : Good weight ⟨66,11,62504014,280809895⟩ := move_good p760 66

set_option maxRecDepth 30000 in
private theorem p762 : Good weight ⟨66,11,1796974,280809895⟩ := join_good p750 p761

set_option maxRecDepth 30000 in
private theorem p763 : Good weight ⟨67,12,63611489,342624410⟩ := move_good p762 67

set_option maxRecDepth 30000 in
private theorem p764 : Good weight ⟨67,12,1664574,342624410⟩ := join_good p752 p763

set_option maxRecDepth 30000 in
private theorem p765 : Good weight ⟨68,13,66362086,407321922⟩ := move_good p764 68

set_option maxRecDepth 30000 in
private theorem p766 : Good weight ⟨68,13,1625470,407321922⟩ := join_good p754 p765

set_option maxRecDepth 30000 in
private theorem p767 : Good weight ⟨69,14,70835104,476531556⟩ := move_good p766 69

set_option maxRecDepth 30000 in
private theorem p768 : Good weight ⟨69,14,1737921,476531556⟩ := join_good p756 p767

set_option maxRecDepth 30000 in
private theorem p769 : Good weight ⟨65,9,4125174,179766350⟩ := FourthSuffixBank.Cert.stage65 (9,4125174,179766350) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p770 : Good weight ⟨66,10,64534871,240176047⟩ := move_good p769 66

set_option maxRecDepth 30000 in
private theorem p771 : Good weight ⟨66,10,2094317,240176047⟩ := join_good p760 p770

set_option maxRecDepth 30000 in
private theorem p772 : Good weight ⟨67,11,63908832,301990562⟩ := move_good p771 67

set_option maxRecDepth 30000 in
private theorem p773 : Good weight ⟨67,11,1796974,301990562⟩ := join_good p762 p772

set_option maxRecDepth 30000 in
private theorem p774 : Good weight ⟨68,12,66494486,366688074⟩ := move_good p773 68

set_option maxRecDepth 30000 in
private theorem p775 : Good weight ⟨68,12,1664574,366688074⟩ := join_good p764 p774

set_option maxRecDepth 30000 in
private theorem p776 : Good weight ⟨69,13,70874208,435897708⟩ := move_good p775 69

set_option maxRecDepth 30000 in
private theorem p777 : Good weight ⟨69,13,1625470,435897708⟩ := join_good p766 p776

set_option maxRecDepth 30000 in
private theorem p778 : Good weight ⟨70,14,77213498,511485736⟩ := move_good p777 70

set_option maxRecDepth 30000 in
private theorem p779 : Good weight ⟨70,14,1737921,511485736⟩ := join_good p768 p778

set_option maxRecDepth 30000 in
private theorem p780 : Good weight ⟨66,9,4125174,197260931⟩ := FourthSuffixBank.Cert.stage66 (9,4125174,197260931) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p781 : Good weight ⟨67,10,65939689,259075446⟩ := move_good p780 67

set_option maxRecDepth 30000 in
private theorem p782 : Good weight ⟨67,10,2094317,259075446⟩ := join_good p771 p781

set_option maxRecDepth 30000 in
private theorem p783 : Good weight ⟨68,11,66791829,323772958⟩ := move_good p782 68

set_option maxRecDepth 30000 in
private theorem p784 : Good weight ⟨68,11,1796974,323772958⟩ := join_good p773 p783

set_option maxRecDepth 30000 in
private theorem p785 : Good weight ⟨69,12,71006608,392982592⟩ := move_good p784 69

set_option maxRecDepth 30000 in
private theorem p786 : Good weight ⟨69,12,1664574,392982592⟩ := join_good p775 p785

set_option maxRecDepth 30000 in
private theorem p787 : Good weight ⟨70,13,77252602,468570620⟩ := move_good p786 70

set_option maxRecDepth 30000 in
private theorem p788 : Good weight ⟨70,13,1625470,468570620⟩ := join_good p777 p787

set_option maxRecDepth 30000 in
private theorem p789 : Good weight ⟨71,14,82279131,549224281⟩ := move_good p788 71

set_option maxRecDepth 30000 in
private theorem p790 : Good weight ⟨71,14,1737921,549224281⟩ := join_good p779 p789

set_option maxRecDepth 30000 in
private theorem p791 : Good weight ⟨67,9,4125174,215140409⟩ := FourthSuffixBank.Cert.stage67 (9,4125174,215140409) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p792 : Good weight ⟨68,10,68822686,279837921⟩ := move_good p791 68

set_option maxRecDepth 30000 in
private theorem p793 : Good weight ⟨68,10,2094317,279837921⟩ := join_good p782 p792

set_option maxRecDepth 30000 in
private theorem p794 : Good weight ⟨69,11,71303951,349047555⟩ := move_good p793 69

set_option maxRecDepth 30000 in
private theorem p795 : Good weight ⟨69,11,1796974,349047555⟩ := join_good p784 p794

set_option maxRecDepth 30000 in
private theorem p796 : Good weight ⟨70,12,77385002,424635583⟩ := move_good p795 70

set_option maxRecDepth 30000 in
private theorem p797 : Good weight ⟨70,12,1664574,424635583⟩ := join_good p786 p796

set_option maxRecDepth 30000 in
private theorem p798 : Good weight ⟨71,13,82318235,505289244⟩ := move_good p797 71

set_option maxRecDepth 30000 in
private theorem p799 : Good weight ⟨71,13,1625470,505289244⟩ := join_good p788 p798

set_option maxRecDepth 30000 in
private theorem p800 : Good weight ⟨72,14,87595207,591258981⟩ := move_good p799 72

set_option maxRecDepth 30000 in
private theorem p801 : Good weight ⟨72,14,1737921,591258981⟩ := join_good p790 p800

set_option maxRecDepth 30000 in
private theorem p802 : Good weight ⟨68,9,4125174,220000000⟩ := FourthSuffixBank.Cert.stage68 (9,4125174,220000000) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p803 : Good weight ⟨69,10,73334808,289209634⟩ := move_good p802 69

set_option maxRecDepth 30000 in
private theorem p804 : Good weight ⟨69,10,2094317,289209634⟩ := join_good p793 p803

set_option maxRecDepth 30000 in
private theorem p805 : Good weight ⟨70,11,77682345,364797662⟩ := move_good p804 70

set_option maxRecDepth 30000 in
private theorem p806 : Good weight ⟨70,11,1796974,364797662⟩ := join_good p795 p805

set_option maxRecDepth 30000 in
private theorem p807 : Good weight ⟨71,12,82450635,445451323⟩ := move_good p806 71

set_option maxRecDepth 30000 in
private theorem p808 : Good weight ⟨71,12,1664574,445451323⟩ := join_good p797 p807

set_option maxRecDepth 30000 in
private theorem p809 : Good weight ⟨72,13,87634311,531421060⟩ := move_good p808 72

set_option maxRecDepth 30000 in
private theorem p810 : Good weight ⟨72,13,1625470,531421060⟩ := join_good p799 p809

set_option maxRecDepth 30000 in
private theorem p811 : Good weight ⟨73,14,91282398,621077988⟩ := move_good p810 73

set_option maxRecDepth 30000 in
private theorem p812 : Good weight ⟨73,14,1737921,621077988⟩ := join_good p801 p811

set_option maxRecDepth 30000 in
private theorem p813 : Good weight ⟨68,8,15976560,161551146⟩ := FourthSuffixBank.Cert.stage68 (8,15976560,161551146) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p814 : Good weight ⟨69,9,85186194,230760780⟩ := move_good p813 69

set_option maxRecDepth 30000 in
private theorem p815 : Good weight ⟨69,9,4125174,230760780⟩ := join_good p802 p814

set_option maxRecDepth 30000 in
private theorem p816 : Good weight ⟨70,10,79713202,306348808⟩ := move_good p815 70

set_option maxRecDepth 30000 in
private theorem p817 : Good weight ⟨70,10,2094317,306348808⟩ := join_good p804 p816

set_option maxRecDepth 30000 in
private theorem p818 : Good weight ⟨71,11,82747978,387002469⟩ := move_good p817 71

set_option maxRecDepth 30000 in
private theorem p819 : Good weight ⟨71,11,1796974,387002469⟩ := join_good p806 p818

set_option maxRecDepth 30000 in
private theorem p820 : Good weight ⟨72,12,87766711,472972206⟩ := move_good p819 72

set_option maxRecDepth 30000 in
private theorem p821 : Good weight ⟨72,12,1664574,472972206⟩ := join_good p808 p820

set_option maxRecDepth 30000 in
private theorem p822 : Good weight ⟨73,13,91321502,562629134⟩ := move_good p821 73

set_option maxRecDepth 30000 in
private theorem p823 : Good weight ⟨73,13,1625470,562629134⟩ := join_good p810 p822

set_option maxRecDepth 30000 in
private theorem p824 : Good weight ⟨74,14,97033991,658037655⟩ := move_good p823 74

set_option maxRecDepth 30000 in
private theorem p825 : Good weight ⟨74,14,1737921,658037655⟩ := join_good p812 p824

set_option maxRecDepth 30000 in
private theorem p826 : Good weight ⟨69,8,15976560,178358927⟩ := FourthSuffixBank.Cert.stage69 (8,15976560,178358927) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p827 : Good weight ⟨70,9,91564588,253946955⟩ := move_good p826 70

set_option maxRecDepth 30000 in
private theorem p828 : Good weight ⟨70,9,4125174,253946955⟩ := join_good p815 p827

set_option maxRecDepth 30000 in
private theorem p829 : Good weight ⟨71,10,84778835,334600616⟩ := move_good p828 71

set_option maxRecDepth 30000 in
private theorem p830 : Good weight ⟨71,10,2094317,334600616⟩ := join_good p817 p829

set_option maxRecDepth 30000 in
private theorem p831 : Good weight ⟨72,11,88064054,420570353⟩ := move_good p830 72

set_option maxRecDepth 30000 in
private theorem p832 : Good weight ⟨72,11,1796974,420570353⟩ := join_good p819 p831

set_option maxRecDepth 30000 in
private theorem p833 : Good weight ⟨73,12,91453902,510227281⟩ := move_good p832 73

set_option maxRecDepth 30000 in
private theorem p834 : Good weight ⟨73,12,1664574,510227281⟩ := join_good p821 p833

set_option maxRecDepth 30000 in
private theorem p835 : Good weight ⟨74,13,97073095,605635802⟩ := move_good p834 74

set_option maxRecDepth 30000 in
private theorem p836 : Good weight ⟨74,13,1625470,605635802⟩ := join_good p823 p835

set_option maxRecDepth 30000 in
private theorem p837 : Good weight ⟨75,14,105127957,709138289⟩ := move_good p836 75

set_option maxRecDepth 30000 in
private theorem p838 : Good weight ⟨75,14,1737921,709138289⟩ := join_good p825 p837

set_option maxRecDepth 30000 in
private theorem p839 : Good weight ⟨30,15,2020438,5977393⟩ := FourthSuffixBank.Cert.stage30 (15,2020438,5977393) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p840 : Good weight ⟨31,15,3293342,7295135⟩ := move_good p0 31

set_option maxRecDepth 30000 in
private theorem p841 : Good weight ⟨31,15,2020438,7295135⟩ := join_good p839 p840

set_option maxRecDepth 30000 in
private theorem p842 : Good weight ⟨32,15,3791606,8798551⟩ := move_good p3 32

set_option maxRecDepth 30000 in
private theorem p843 : Good weight ⟨32,15,2020438,8798551⟩ := join_good p841 p842

set_option maxRecDepth 30000 in
private theorem p844 : Good weight ⟨33,15,3904111,10424179⟩ := move_good p8 33

set_option maxRecDepth 30000 in
private theorem p845 : Good weight ⟨33,15,2020438,10424179⟩ := join_good p843 p844

set_option maxRecDepth 30000 in
private theorem p846 : Good weight ⟨34,15,4269476,12161100⟩ := move_good p15 34

set_option maxRecDepth 30000 in
private theorem p847 : Good weight ⟨34,15,2020438,12161100⟩ := join_good p845 p846

set_option maxRecDepth 30000 in
private theorem p848 : Good weight ⟨35,15,4679220,14032875⟩ := move_good p69 35

set_option maxRecDepth 30000 in
private theorem p849 : Good weight ⟨35,15,2020438,14032875⟩ := join_good p847 p848

set_option maxRecDepth 30000 in
private theorem p850 : Good weight ⟨36,15,4978739,15598501⟩ := move_good p116 36

set_option maxRecDepth 30000 in
private theorem p851 : Good weight ⟨36,15,2020438,15598501⟩ := join_good p849 p850

set_option maxRecDepth 30000 in
private theorem p852 : Good weight ⟨37,15,5470192,17294978⟩ := move_good p141 37

set_option maxRecDepth 30000 in
private theorem p853 : Good weight ⟨37,15,2020438,17294978⟩ := join_good p851 p852

set_option maxRecDepth 30000 in
private theorem p854 : Good weight ⟨38,15,6015528,19508275⟩ := move_good p204 38

set_option maxRecDepth 30000 in
private theorem p855 : Good weight ⟨38,15,2020438,19508275⟩ := join_good p853 p854

set_option maxRecDepth 30000 in
private theorem p856 : Good weight ⟨39,15,6209934,21427816⟩ := move_good p244 39

set_option maxRecDepth 30000 in
private theorem p857 : Good weight ⟨39,15,2020438,21427816⟩ := join_good p855 p856

set_option maxRecDepth 30000 in
private theorem p858 : Good weight ⟨40,15,7283185,23903003⟩ := move_good p256 40

set_option maxRecDepth 30000 in
private theorem p859 : Good weight ⟨40,15,2020438,23903003⟩ := join_good p857 p858

set_option maxRecDepth 30000 in
private theorem p860 : Good weight ⟨41,15,7519121,26473309⟩ := move_good p310 41

set_option maxRecDepth 30000 in
private theorem p861 : Good weight ⟨41,15,2020438,26473309⟩ := join_good p859 p860

set_option maxRecDepth 30000 in
private theorem p862 : Good weight ⟨42,15,8013498,28571032⟩ := move_good p334 42

set_option maxRecDepth 30000 in
private theorem p863 : Good weight ⟨42,15,2020438,28571032⟩ := join_good p861 p862

set_option maxRecDepth 30000 in
private theorem p864 : Good weight ⟨43,15,8272251,31372192⟩ := move_good p402 43

set_option maxRecDepth 30000 in
private theorem p865 : Good weight ⟨43,15,2020438,31372192⟩ := join_good p863 p864

set_option maxRecDepth 30000 in
private theorem p866 : Good weight ⟨44,15,9996752,34271941⟩ := move_good p429 44

set_option maxRecDepth 30000 in
private theorem p867 : Good weight ⟨44,15,2020438,34271941⟩ := join_good p865 p866

set_option maxRecDepth 30000 in
private theorem p868 : Good weight ⟨45,15,12041977,39638761⟩ := move_good p534 45

set_option maxRecDepth 30000 in
private theorem p869 : Good weight ⟨45,15,2020438,39638761⟩ := join_good p867 p868

set_option maxRecDepth 30000 in
private theorem p870 : Good weight ⟨46,15,12801412,44878564⟩ := move_good p591 46

set_option maxRecDepth 30000 in
private theorem p871 : Good weight ⟨46,15,2020438,44878564⟩ := join_good p869 p870

set_option maxRecDepth 30000 in
private theorem p872 : Good weight ⟨47,15,13196498,71443054⟩ := move_good p598 47

set_option maxRecDepth 30000 in
private theorem p873 : Good weight ⟨47,15,2020438,71443054⟩ := join_good p871 p872

set_option maxRecDepth 30000 in
private theorem p874 : Good weight ⟨48,15,14018319,79689526⟩ := move_good p605 48

set_option maxRecDepth 30000 in
private theorem p875 : Good weight ⟨48,15,2020438,79689526⟩ := join_good p873 p874

set_option maxRecDepth 30000 in
private theorem p876 : Good weight ⟨49,15,15332957,88207832⟩ := move_good p612 49

set_option maxRecDepth 30000 in
private theorem p877 : Good weight ⟨49,15,2020438,88207832⟩ := join_good p875 p876

set_option maxRecDepth 30000 in
private theorem p878 : Good weight ⟨50,15,15793765,95830836⟩ := move_good p619 50

set_option maxRecDepth 30000 in
private theorem p879 : Good weight ⟨50,15,2020438,95830836⟩ := join_good p877 p878

set_option maxRecDepth 30000 in
private theorem p880 : Good weight ⟨51,15,18275946,106968002⟩ := move_good p626 51

set_option maxRecDepth 30000 in
private theorem p881 : Good weight ⟨51,15,2020438,106968002⟩ := join_good p879 p880

set_option maxRecDepth 30000 in
private theorem p882 : Good weight ⟨52,15,19914881,118497191⟩ := move_good p633 52

set_option maxRecDepth 30000 in
private theorem p883 : Good weight ⟨52,15,2020438,118497191⟩ := join_good p881 p882

set_option maxRecDepth 30000 in
private theorem p884 : Good weight ⟨53,15,21672715,130379646⟩ := move_good p640 53

set_option maxRecDepth 30000 in
private theorem p885 : Good weight ⟨53,15,2020438,130379646⟩ := join_good p883 p884

set_option maxRecDepth 30000 in
private theorem p886 : Good weight ⟨54,15,23555064,144719941⟩ := move_good p647 54

set_option maxRecDepth 30000 in
private theorem p887 : Good weight ⟨54,15,2020438,144719941⟩ := join_good p885 p886

set_option maxRecDepth 30000 in
private theorem p888 : Good weight ⟨55,15,24211173,158253020⟩ := move_good p654 55

set_option maxRecDepth 30000 in
private theorem p889 : Good weight ⟨55,15,2020438,158253020⟩ := join_good p887 p888

set_option maxRecDepth 30000 in
private theorem p890 : Good weight ⟨56,15,26268502,170938797⟩ := move_good p661 56

set_option maxRecDepth 30000 in
private theorem p891 : Good weight ⟨56,15,2020438,170938797⟩ := join_good p889 p890

set_option maxRecDepth 30000 in
private theorem p892 : Good weight ⟨57,15,27716419,187852943⟩ := move_good p668 57

set_option maxRecDepth 30000 in
private theorem p893 : Good weight ⟨57,15,2020438,187852943⟩ := join_good p891 p892

set_option maxRecDepth 30000 in
private theorem p894 : Good weight ⟨58,15,28463954,201381428⟩ := move_good p675 58

set_option maxRecDepth 30000 in
private theorem p895 : Good weight ⟨58,15,2020438,201381428⟩ := join_good p893 p894

set_option maxRecDepth 30000 in
private theorem p896 : Good weight ⟨59,15,32446466,219359727⟩ := move_good p682 59

set_option maxRecDepth 30000 in
private theorem p897 : Good weight ⟨59,15,2020438,219359727⟩ := join_good p895 p896

set_option maxRecDepth 30000 in
private theorem p898 : Good weight ⟨60,15,38749896,240716702⟩ := move_good p689 60

set_option maxRecDepth 30000 in
private theorem p899 : Good weight ⟨60,15,2020438,240716702⟩ := join_good p897 p898

set_option maxRecDepth 30000 in
private theorem p900 : Good weight ⟨61,15,40716887,265426413⟩ := move_good p696 61

set_option maxRecDepth 30000 in
private theorem p901 : Good weight ⟨61,15,2020438,265426413⟩ := join_good p899 p900

set_option maxRecDepth 30000 in
private theorem p902 : Good weight ⟨62,15,41729275,289213952⟩ := move_good p703 62

set_option maxRecDepth 30000 in
private theorem p903 : Good weight ⟨62,15,2020438,289213952⟩ := join_good p901 p902

set_option maxRecDepth 30000 in
private theorem p904 : Good weight ⟨63,15,43813084,312014991⟩ := move_good p710 63

set_option maxRecDepth 30000 in
private theorem p905 : Good weight ⟨63,15,2020438,312014991⟩ := join_good p903 p904

set_option maxRecDepth 30000 in
private theorem p906 : Good weight ⟨64,15,51752974,342948854⟩ := move_good p717 64

set_option maxRecDepth 30000 in
private theorem p907 : Good weight ⟨64,15,2020438,342948854⟩ := join_good p905 p906

set_option maxRecDepth 30000 in
private theorem p908 : Good weight ⟨65,15,55479245,372058821⟩ := move_good p724 65

set_option maxRecDepth 30000 in
private theorem p909 : Good weight ⟨65,15,2020438,372058821⟩ := join_good p907 p908

set_option maxRecDepth 30000 in
private theorem p910 : Good weight ⟨66,15,62147618,409172830⟩ := move_good p731 66

set_option maxRecDepth 30000 in
private theorem p911 : Good weight ⟨66,15,2020438,409172830⟩ := join_good p909 p910

set_option maxRecDepth 30000 in
private theorem p912 : Good weight ⟨67,15,63552436,445980589⟩ := move_good p738 67

set_option maxRecDepth 30000 in
private theorem p913 : Good weight ⟨67,15,2020438,445980589⟩ := join_good p911 p912

set_option maxRecDepth 30000 in
private theorem p914 : Good weight ⟨68,15,66435433,476070526⟩ := move_good p747 68

set_option maxRecDepth 30000 in
private theorem p915 : Good weight ⟨68,15,2020438,476070526⟩ := join_good p913 p914

set_option maxRecDepth 30000 in
private theorem p916 : Good weight ⟨69,15,70947555,515356815⟩ := move_good p756 69

set_option maxRecDepth 30000 in
private theorem p917 : Good weight ⟨69,15,2020438,515356815⟩ := join_good p915 p916

set_option maxRecDepth 30000 in
private theorem p918 : Good weight ⟨70,15,77325949,552119584⟩ := move_good p768 70

set_option maxRecDepth 30000 in
private theorem p919 : Good weight ⟨70,15,2020438,552119584⟩ := join_good p917 p918

set_option maxRecDepth 30000 in
private theorem p920 : Good weight ⟨71,15,82391582,592139397⟩ := move_good p779 71

set_option maxRecDepth 30000 in
private theorem p921 : Good weight ⟨71,15,2020438,592139397⟩ := join_good p919 p920

set_option maxRecDepth 30000 in
private theorem p922 : Good weight ⟨72,15,87707658,635194018⟩ := move_good p790 72

set_option maxRecDepth 30000 in
private theorem p923 : Good weight ⟨72,15,2020438,635194018⟩ := join_good p921 p922

set_option maxRecDepth 30000 in
private theorem p924 : Good weight ⟨73,15,91394849,680915909⟩ := move_good p801 73

set_option maxRecDepth 30000 in
private theorem p925 : Good weight ⟨73,15,2020438,680915909⟩ := join_good p923 p924

set_option maxRecDepth 30000 in
private theorem p926 : Good weight ⟨74,15,97146442,716486509⟩ := move_good p812 74

set_option maxRecDepth 30000 in
private theorem p927 : Good weight ⟨74,15,2020438,716486509⟩ := join_good p925 p926

set_option maxRecDepth 30000 in
private theorem p928 : Good weight ⟨75,15,105240408,761540142⟩ := move_good p825 75

set_option maxRecDepth 30000 in
private theorem p929 : Good weight ⟨75,15,2020438,761540142⟩ := join_good p927 p928

set_option maxRecDepth 30000 in
private theorem p930 : Good weight ⟨76,15,109475261,816875629⟩ := move_good p838 76

set_option maxRecDepth 30000 in
private theorem p931 : Good weight ⟨76,15,2020438,816875629⟩ := join_good p929 p930

set_option maxRecDepth 30000 in
private theorem p932 : Good weight ⟨30,16,2258117,6259910⟩ := by
  have eq : flip weight ⟨30,14,1737921,5739714⟩ = ⟨30,16,2258117,6259910⟩ := by decide +kernel
  exact eq ▸ flip_good p0

set_option maxRecDepth 30000 in
private theorem p933 : Good weight ⟨31,16,3575859,7532814⟩ := move_good p839 31

set_option maxRecDepth 30000 in
private theorem p934 : Good weight ⟨31,16,2258117,7532814⟩ := join_good p932 p933

set_option maxRecDepth 30000 in
private theorem p935 : Good weight ⟨32,16,4074123,9348820⟩ := move_good p841 32

set_option maxRecDepth 30000 in
private theorem p936 : Good weight ⟨32,16,2258117,9348820⟩ := join_good p934 p935

set_option maxRecDepth 30000 in
private theorem p937 : Good weight ⟨33,16,4186628,10964741⟩ := move_good p843 33

set_option maxRecDepth 30000 in
private theorem p938 : Good weight ⟨33,16,2258117,10964741⟩ := join_good p936 p937

set_option maxRecDepth 30000 in
private theorem p939 : Good weight ⟨34,16,4551993,12955734⟩ := move_good p845 34

set_option maxRecDepth 30000 in
private theorem p940 : Good weight ⟨34,16,2258117,12955734⟩ := join_good p938 p939

set_option maxRecDepth 30000 in
private theorem p941 : Good weight ⟨35,16,4961737,15102399⟩ := move_good p847 35

set_option maxRecDepth 30000 in
private theorem p942 : Good weight ⟨35,16,2258117,15102399⟩ := join_good p940 p941

set_option maxRecDepth 30000 in
private theorem p943 : Good weight ⟨36,16,5261256,17273693⟩ := move_good p849 36

set_option maxRecDepth 30000 in
private theorem p944 : Good weight ⟨36,16,2258117,17273693⟩ := join_good p942 p943

set_option maxRecDepth 30000 in
private theorem p945 : Good weight ⟨37,16,5752709,19330772⟩ := move_good p851 37

set_option maxRecDepth 30000 in
private theorem p946 : Good weight ⟨37,16,2258117,19330772⟩ := join_good p944 p945

set_option maxRecDepth 30000 in
private theorem p947 : Good weight ⟨38,16,6298045,21572585⟩ := move_good p853 38

set_option maxRecDepth 30000 in
private theorem p948 : Good weight ⟨38,16,2258117,21572585⟩ := join_good p946 p947

set_option maxRecDepth 30000 in
private theorem p949 : Good weight ⟨39,16,6492451,23980288⟩ := move_good p855 39

set_option maxRecDepth 30000 in
private theorem p950 : Good weight ⟨39,16,2258117,23980288⟩ := join_good p948 p949

set_option maxRecDepth 30000 in
private theorem p951 : Good weight ⟨40,16,7565702,26973080⟩ := move_good p857 40

set_option maxRecDepth 30000 in
private theorem p952 : Good weight ⟨40,16,2258117,26973080⟩ := join_good p950 p951

set_option maxRecDepth 30000 in
private theorem p953 : Good weight ⟨41,16,7801638,29684203⟩ := move_good p859 41

set_option maxRecDepth 30000 in
private theorem p954 : Good weight ⟨41,16,2258117,29684203⟩ := join_good p952 p953

set_option maxRecDepth 30000 in
private theorem p955 : Good weight ⟨42,16,8296015,32748886⟩ := move_good p861 42

set_option maxRecDepth 30000 in
private theorem p956 : Good weight ⟨42,16,2258117,32748886⟩ := join_good p954 p955

set_option maxRecDepth 30000 in
private theorem p957 : Good weight ⟨43,16,8554768,35105362⟩ := move_good p863 43

set_option maxRecDepth 30000 in
private theorem p958 : Good weight ⟨43,16,2258117,35105362⟩ := join_good p956 p957

set_option maxRecDepth 30000 in
private theorem p959 : Good weight ⟨44,16,10279269,39631023⟩ := move_good p865 44

set_option maxRecDepth 30000 in
private theorem p960 : Good weight ⟨44,16,2258117,39631023⟩ := join_good p958 p959

set_option maxRecDepth 30000 in
private theorem p961 : Good weight ⟨45,16,12324494,44575997⟩ := move_good p867 45

set_option maxRecDepth 30000 in
private theorem p962 : Good weight ⟨45,16,2258117,44575997⟩ := join_good p960 p961

set_option maxRecDepth 30000 in
private theorem p963 : Good weight ⟨46,16,13083929,50702252⟩ := move_good p869 46

set_option maxRecDepth 30000 in
private theorem p964 : Good weight ⟨46,16,2258117,50702252⟩ := join_good p962 p963

set_option maxRecDepth 30000 in
private theorem p965 : Good weight ⟨47,16,13479015,56337141⟩ := move_good p871 47

set_option maxRecDepth 30000 in
private theorem p966 : Good weight ⟨47,16,2258117,56337141⟩ := join_good p964 p965

set_option maxRecDepth 30000 in
private theorem p967 : Good weight ⟨48,16,14300836,83723452⟩ := move_good p873 48

set_option maxRecDepth 30000 in
private theorem p968 : Good weight ⟨48,16,2258117,83723452⟩ := join_good p966 p967

set_option maxRecDepth 30000 in
private theorem p969 : Good weight ⟨49,16,15615474,93284562⟩ := move_good p875 49

set_option maxRecDepth 30000 in
private theorem p970 : Good weight ⟨49,16,2258117,93284562⟩ := join_good p968 p969

set_option maxRecDepth 30000 in
private theorem p971 : Good weight ⟨50,16,16076282,102263676⟩ := move_good p877 50

set_option maxRecDepth 30000 in
private theorem p972 : Good weight ⟨50,16,2258117,102263676⟩ := join_good p970 p971

set_option maxRecDepth 30000 in
private theorem p973 : Good weight ⟨51,16,18558463,112368861⟩ := move_good p879 51

set_option maxRecDepth 30000 in
private theorem p974 : Good weight ⟨51,16,2258117,112368861⟩ := join_good p972 p973

set_option maxRecDepth 30000 in
private theorem p975 : Good weight ⟨52,16,20197398,125144962⟩ := move_good p881 52

set_option maxRecDepth 30000 in
private theorem p976 : Good weight ⟨52,16,2258117,125144962⟩ := join_good p974 p975

set_option maxRecDepth 30000 in
private theorem p977 : Good weight ⟨53,16,21955232,138431985⟩ := move_good p883 53

set_option maxRecDepth 30000 in
private theorem p978 : Good weight ⟨53,16,2258117,138431985⟩ := join_good p976 p977

set_option maxRecDepth 30000 in
private theorem p979 : Good weight ⟨54,16,23837581,152196789⟩ := move_good p885 54

set_option maxRecDepth 30000 in
private theorem p980 : Good weight ⟨54,16,2258117,152196789⟩ := join_good p978 p979

set_option maxRecDepth 30000 in
private theorem p981 : Good weight ⟨55,16,24493690,167193193⟩ := move_good p887 55

set_option maxRecDepth 30000 in
private theorem p982 : Good weight ⟨55,16,2258117,167193193⟩ := join_good p980 p981

set_option maxRecDepth 30000 in
private theorem p983 : Good weight ⟨56,16,26551019,182783601⟩ := move_good p889 56

set_option maxRecDepth 30000 in
private theorem p984 : Good weight ⟨56,16,2258117,182783601⟩ := join_good p982 p983

set_option maxRecDepth 30000 in
private theorem p985 : Good weight ⟨57,16,27998936,196917295⟩ := move_good p891 57

set_option maxRecDepth 30000 in
private theorem p986 : Good weight ⟨57,16,2258117,196917295⟩ := join_good p984 p985

set_option maxRecDepth 30000 in
private theorem p987 : Good weight ⟨58,16,28746471,214578976⟩ := move_good p893 58

set_option maxRecDepth 30000 in
private theorem p988 : Good weight ⟨58,16,2258117,214578976⟩ := join_good p986 p987

set_option maxRecDepth 30000 in
private theorem p989 : Good weight ⟨59,16,32728983,232089973⟩ := move_good p895 59

set_option maxRecDepth 30000 in
private theorem p990 : Good weight ⟨59,16,2258117,232089973⟩ := join_good p988 p989

set_option maxRecDepth 30000 in
private theorem p991 : Good weight ⟨60,16,39032413,256371702⟩ := move_good p897 60

set_option maxRecDepth 30000 in
private theorem p992 : Good weight ⟨60,16,2258117,256371702⟩ := join_good p990 p991

set_option maxRecDepth 30000 in
private theorem p993 : Good weight ⟨61,16,40999404,279695668⟩ := move_good p899 61

set_option maxRecDepth 30000 in
private theorem p994 : Good weight ⟨61,16,2258117,279695668⟩ := join_good p992 p993

set_option maxRecDepth 30000 in
private theorem p995 : Good weight ⟨62,16,42011792,305417767⟩ := move_good p901 62

set_option maxRecDepth 30000 in
private theorem p996 : Good weight ⟨62,16,2258117,305417767⟩ := join_good p994 p995

set_option maxRecDepth 30000 in
private theorem p997 : Good weight ⟨63,16,44095601,331289115⟩ := move_good p903 63

set_option maxRecDepth 30000 in
private theorem p998 : Good weight ⟨63,16,2258117,331289115⟩ := join_good p996 p997

set_option maxRecDepth 30000 in
private theorem p999 : Good weight ⟨64,16,52035491,362030044⟩ := move_good p905 64

set_option maxRecDepth 30000 in
private theorem p1000 : Good weight ⟨64,16,2258117,362030044⟩ := join_good p998 p999

set_option maxRecDepth 30000 in
private theorem p1001 : Good weight ⟨65,16,55761762,396690178⟩ := move_good p907 65

set_option maxRecDepth 30000 in
private theorem p1002 : Good weight ⟨65,16,2258117,396690178⟩ := join_good p1000 p1001

set_option maxRecDepth 30000 in
private theorem p1003 : Good weight ⟨66,16,62430135,432468518⟩ := move_good p909 66

set_option maxRecDepth 30000 in
private theorem p1004 : Good weight ⟨66,16,2258117,432468518⟩ := join_good p1002 p1003

set_option maxRecDepth 30000 in
private theorem p1005 : Good weight ⟨67,16,63834953,470987345⟩ := move_good p911 67

set_option maxRecDepth 30000 in
private theorem p1006 : Good weight ⟨67,16,2258117,470987345⟩ := join_good p1004 p1005

set_option maxRecDepth 30000 in
private theorem p1007 : Good weight ⟨68,16,66717950,510678101⟩ := move_good p913 68

set_option maxRecDepth 30000 in
private theorem p1008 : Good weight ⟨68,16,2258117,510678101⟩ := join_good p1006 p1007

set_option maxRecDepth 30000 in
private theorem p1009 : Good weight ⟨69,16,71230072,545280160⟩ := move_good p915 69

set_option maxRecDepth 30000 in
private theorem p1010 : Good weight ⟨69,16,2258117,545280160⟩ := join_good p1008 p1009

set_option maxRecDepth 30000 in
private theorem p1011 : Good weight ⟨70,16,77608466,590944843⟩ := move_good p917 70

set_option maxRecDepth 30000 in
private theorem p1012 : Good weight ⟨70,16,2258117,590944843⟩ := join_good p1010 p1011

set_option maxRecDepth 30000 in
private theorem p1013 : Good weight ⟨71,16,82674099,632773245⟩ := move_good p919 71

set_option maxRecDepth 30000 in
private theorem p1014 : Good weight ⟨71,16,2258117,632773245⟩ := join_good p1012 p1013

set_option maxRecDepth 30000 in
private theorem p1015 : Good weight ⟨72,16,87990175,678109134⟩ := move_good p921 72

set_option maxRecDepth 30000 in
private theorem p1016 : Good weight ⟨72,16,2258117,678109134⟩ := join_good p1014 p1015

set_option maxRecDepth 30000 in
private theorem p1017 : Good weight ⟨73,16,91677366,724850946⟩ := move_good p923 73

set_option maxRecDepth 30000 in
private theorem p1018 : Good weight ⟨73,16,2258117,724850946⟩ := join_good p1016 p1017

set_option maxRecDepth 30000 in
private theorem p1019 : Good weight ⟨74,16,97428959,776324430⟩ := move_good p925 74

set_option maxRecDepth 30000 in
private theorem p1020 : Good weight ⟨74,16,2258117,776324430⟩ := join_good p1018 p1019

set_option maxRecDepth 30000 in
private theorem p1021 : Good weight ⟨75,16,105522925,819988996⟩ := move_good p927 75

set_option maxRecDepth 30000 in
private theorem p1022 : Good weight ⟨75,16,2258117,819988996⟩ := join_good p1020 p1021

set_option maxRecDepth 30000 in
private theorem p1023 : Good weight ⟨76,16,109757778,869277482⟩ := move_good p929 76

set_option maxRecDepth 30000 in
private theorem p1024 : Good weight ⟨76,16,2258117,869277482⟩ := join_good p1022 p1023

set_option maxRecDepth 30000 in
private theorem p1025 : Good weight ⟨77,16,118615992,933471183⟩ := move_good p931 77

set_option maxRecDepth 30000 in
private theorem p1026 : Good weight ⟨77,16,2258117,933471183⟩ := join_good p1024 p1025

set_option maxRecDepth 30000 in
private theorem p1027 : Good weight ⟨30,17,2808386,6372361⟩ := by
  have eq : flip weight ⟨30,13,1625470,5189445⟩ = ⟨30,17,2808386,6372361⟩ := by decide +kernel
  exact eq ▸ flip_good p1

set_option maxRecDepth 30000 in
private theorem p1028 : Good weight ⟨31,17,3813538,7815331⟩ := move_good p932 31

set_option maxRecDepth 30000 in
private theorem p1029 : Good weight ⟨31,17,2808386,7815331⟩ := join_good p1027 p1028

set_option maxRecDepth 30000 in
private theorem p1030 : Good weight ⟨32,17,4311802,9586499⟩ := move_good p934 32

set_option maxRecDepth 30000 in
private theorem p1031 : Good weight ⟨32,17,2808386,9586499⟩ := join_good p1029 p1030

set_option maxRecDepth 30000 in
private theorem p1032 : Good weight ⟨33,17,4424307,11515010⟩ := move_good p936 33

set_option maxRecDepth 30000 in
private theorem p1033 : Good weight ⟨33,17,2808386,11515010⟩ := join_good p1031 p1032

set_option maxRecDepth 30000 in
private theorem p1034 : Good weight ⟨34,17,4789672,13496296⟩ := move_good p938 34

set_option maxRecDepth 30000 in
private theorem p1035 : Good weight ⟨34,17,2808386,13496296⟩ := join_good p1033 p1034

set_option maxRecDepth 30000 in
private theorem p1036 : Good weight ⟨35,17,5199416,15897033⟩ := move_good p940 35

set_option maxRecDepth 30000 in
private theorem p1037 : Good weight ⟨35,17,2808386,15897033⟩ := join_good p1035 p1036

set_option maxRecDepth 30000 in
private theorem p1038 : Good weight ⟨36,17,5498935,18343217⟩ := move_good p942 36

set_option maxRecDepth 30000 in
private theorem p1039 : Good weight ⟨36,17,2808386,18343217⟩ := join_good p1037 p1038

set_option maxRecDepth 30000 in
private theorem p1040 : Good weight ⟨37,17,5990388,21005964⟩ := move_good p944 37

set_option maxRecDepth 30000 in
private theorem p1041 : Good weight ⟨37,17,2808386,21005964⟩ := join_good p1039 p1040

set_option maxRecDepth 30000 in
private theorem p1042 : Good weight ⟨38,17,6535724,23608379⟩ := move_good p946 38

set_option maxRecDepth 30000 in
private theorem p1043 : Good weight ⟨38,17,2808386,23608379⟩ := join_good p1041 p1042

set_option maxRecDepth 30000 in
private theorem p1044 : Good weight ⟨39,17,6730130,26044598⟩ := move_good p948 39

set_option maxRecDepth 30000 in
private theorem p1045 : Good weight ⟨39,17,2808386,26044598⟩ := join_good p1043 p1044

set_option maxRecDepth 30000 in
private theorem p1046 : Good weight ⟨40,17,7803381,29525552⟩ := move_good p950 40

set_option maxRecDepth 30000 in
private theorem p1047 : Good weight ⟨40,17,2808386,29525552⟩ := join_good p1045 p1046

set_option maxRecDepth 30000 in
private theorem p1048 : Good weight ⟨41,17,8039317,32754280⟩ := move_good p952 41

set_option maxRecDepth 30000 in
private theorem p1049 : Good weight ⟨41,17,2808386,32754280⟩ := join_good p1047 p1048

set_option maxRecDepth 30000 in
private theorem p1050 : Good weight ⟨42,17,8533694,35959780⟩ := move_good p954 42

set_option maxRecDepth 30000 in
private theorem p1051 : Good weight ⟨42,17,2808386,35959780⟩ := join_good p1049 p1050

set_option maxRecDepth 30000 in
private theorem p1052 : Good weight ⟨43,17,8792447,39283216⟩ := move_good p956 43

set_option maxRecDepth 30000 in
private theorem p1053 : Good weight ⟨43,17,2808386,39283216⟩ := join_good p1051 p1052

set_option maxRecDepth 30000 in
private theorem p1054 : Good weight ⟨44,17,10516948,43364193⟩ := move_good p958 44

set_option maxRecDepth 30000 in
private theorem p1055 : Good weight ⟨44,17,2808386,43364193⟩ := join_good p1053 p1054

set_option maxRecDepth 30000 in
private theorem p1056 : Good weight ⟨45,17,12562173,49935079⟩ := move_good p960 45

set_option maxRecDepth 30000 in
private theorem p1057 : Good weight ⟨45,17,2808386,49935079⟩ := join_good p1055 p1056

set_option maxRecDepth 30000 in
private theorem p1058 : Good weight ⟨46,17,13321608,55639488⟩ := move_good p962 46

set_option maxRecDepth 30000 in
private theorem p1059 : Good weight ⟨46,17,2808386,55639488⟩ := join_good p1057 p1058

set_option maxRecDepth 30000 in
private theorem p1060 : Good weight ⟨47,17,13716694,62160829⟩ := move_good p964 47

set_option maxRecDepth 30000 in
private theorem p1061 : Good weight ⟨47,17,2808386,62160829⟩ := join_good p1059 p1060

set_option maxRecDepth 30000 in
private theorem p1062 : Good weight ⟨48,17,14538515,68617539⟩ := move_good p966 48

set_option maxRecDepth 30000 in
private theorem p1063 : Good weight ⟨48,17,2808386,68617539⟩ := join_good p1061 p1062

set_option maxRecDepth 30000 in
private theorem p1064 : Good weight ⟨49,17,15853153,97318488⟩ := move_good p968 49

set_option maxRecDepth 30000 in
private theorem p1065 : Good weight ⟨49,17,2808386,97318488⟩ := join_good p1063 p1064

set_option maxRecDepth 30000 in
private theorem p1066 : Good weight ⟨50,17,16313961,107340406⟩ := move_good p970 50

set_option maxRecDepth 30000 in
private theorem p1067 : Good weight ⟨50,17,2808386,107340406⟩ := join_good p1065 p1066

set_option maxRecDepth 30000 in
private theorem p1068 : Good weight ⟨51,17,18796142,118801701⟩ := move_good p972 51

set_option maxRecDepth 30000 in
private theorem p1069 : Good weight ⟨51,17,2808386,118801701⟩ := join_good p1067 p1068

set_option maxRecDepth 30000 in
private theorem p1070 : Good weight ⟨52,17,20435077,130545821⟩ := move_good p974 52

set_option maxRecDepth 30000 in
private theorem p1071 : Good weight ⟨52,17,2808386,130545821⟩ := join_good p1069 p1070

set_option maxRecDepth 30000 in
private theorem p1072 : Good weight ⟨53,17,22192911,145079756⟩ := move_good p976 53

set_option maxRecDepth 30000 in
private theorem p1073 : Good weight ⟨53,17,2808386,145079756⟩ := join_good p1071 p1072

set_option maxRecDepth 30000 in
private theorem p1074 : Good weight ⟨54,17,24075260,160249128⟩ := move_good p978 54

set_option maxRecDepth 30000 in
private theorem p1075 : Good weight ⟨54,17,2808386,160249128⟩ := join_good p1073 p1074

set_option maxRecDepth 30000 in
private theorem p1076 : Good weight ⟨55,17,24731369,174670041⟩ := move_good p980 55

set_option maxRecDepth 30000 in
private theorem p1077 : Good weight ⟨55,17,2808386,174670041⟩ := join_good p1075 p1076

set_option maxRecDepth 30000 in
private theorem p1078 : Good weight ⟨56,17,26788698,191723774⟩ := move_good p982 56

set_option maxRecDepth 30000 in
private theorem p1079 : Good weight ⟨56,17,2808386,191723774⟩ := join_good p1077 p1078

set_option maxRecDepth 30000 in
private theorem p1080 : Good weight ⟨57,17,28236615,208762099⟩ := move_good p984 57

set_option maxRecDepth 30000 in
private theorem p1081 : Good weight ⟨57,17,2808386,208762099⟩ := join_good p1079 p1080

set_option maxRecDepth 30000 in
private theorem p1082 : Good weight ⟨58,17,28984150,223643328⟩ := move_good p986 58

set_option maxRecDepth 30000 in
private theorem p1083 : Good weight ⟨58,17,2808386,223643328⟩ := join_good p1081 p1082

set_option maxRecDepth 30000 in
private theorem p1084 : Good weight ⟨59,17,32966662,245287521⟩ := move_good p988 59

set_option maxRecDepth 30000 in
private theorem p1085 : Good weight ⟨59,17,2808386,245287521⟩ := join_good p1083 p1084

set_option maxRecDepth 30000 in
private theorem p1086 : Good weight ⟨60,17,39270092,269101948⟩ := move_good p990 60

set_option maxRecDepth 30000 in
private theorem p1087 : Good weight ⟨60,17,2808386,269101948⟩ := join_good p1085 p1086

set_option maxRecDepth 30000 in
private theorem p1088 : Good weight ⟨61,17,41237083,295350668⟩ := move_good p992 61

set_option maxRecDepth 30000 in
private theorem p1089 : Good weight ⟨61,17,2808386,295350668⟩ := join_good p1087 p1088

set_option maxRecDepth 30000 in
private theorem p1090 : Good weight ⟨62,17,42249471,319687022⟩ := move_good p994 62

set_option maxRecDepth 30000 in
private theorem p1091 : Good weight ⟨62,17,2808386,319687022⟩ := join_good p1089 p1090

set_option maxRecDepth 30000 in
private theorem p1092 : Good weight ⟨63,17,44333280,347492930⟩ := move_good p996 63

set_option maxRecDepth 30000 in
private theorem p1093 : Good weight ⟨63,17,2808386,347492930⟩ := join_good p1091 p1092

set_option maxRecDepth 30000 in
private theorem p1094 : Good weight ⟨64,17,52273170,381304168⟩ := move_good p998 64

set_option maxRecDepth 30000 in
private theorem p1095 : Good weight ⟨64,17,2808386,381304168⟩ := join_good p1093 p1094

set_option maxRecDepth 30000 in
private theorem p1096 : Good weight ⟨65,17,55999441,415771368⟩ := move_good p1000 65

set_option maxRecDepth 30000 in
private theorem p1097 : Good weight ⟨65,17,2808386,415771368⟩ := join_good p1095 p1096

set_option maxRecDepth 30000 in
private theorem p1098 : Good weight ⟨66,17,62667814,457099875⟩ := move_good p1002 66

set_option maxRecDepth 30000 in
private theorem p1099 : Good weight ⟨66,17,2808386,457099875⟩ := join_good p1097 p1098

set_option maxRecDepth 30000 in
private theorem p1100 : Good weight ⟨67,17,64072632,494283033⟩ := move_good p1004 67

set_option maxRecDepth 30000 in
private theorem p1101 : Good weight ⟨67,17,2808386,494283033⟩ := join_good p1099 p1100

set_option maxRecDepth 30000 in
private theorem p1102 : Good weight ⟨68,17,66955629,535684857⟩ := move_good p1006 68

set_option maxRecDepth 30000 in
private theorem p1103 : Good weight ⟨68,17,2808386,535684857⟩ := join_good p1101 p1102

set_option maxRecDepth 30000 in
private theorem p1104 : Good weight ⟨69,17,71467751,579887735⟩ := move_good p1008 69

set_option maxRecDepth 30000 in
private theorem p1105 : Good weight ⟨69,17,2808386,579887735⟩ := join_good p1103 p1104

set_option maxRecDepth 30000 in
private theorem p1106 : Good weight ⟨70,17,77846145,620868188⟩ := move_good p1010 70

set_option maxRecDepth 30000 in
private theorem p1107 : Good weight ⟨70,17,2808386,620868188⟩ := join_good p1105 p1106

set_option maxRecDepth 30000 in
private theorem p1108 : Good weight ⟨71,17,82911778,671598504⟩ := move_good p1012 71

set_option maxRecDepth 30000 in
private theorem p1109 : Good weight ⟨71,17,2808386,671598504⟩ := join_good p1107 p1108

set_option maxRecDepth 30000 in
private theorem p1110 : Good weight ⟨72,17,88227854,718742982⟩ := move_good p1014 72

set_option maxRecDepth 30000 in
private theorem p1111 : Good weight ⟨72,17,2808386,718742982⟩ := join_good p1109 p1110

set_option maxRecDepth 30000 in
private theorem p1112 : Good weight ⟨73,17,91915045,767766062⟩ := move_good p1016 73

set_option maxRecDepth 30000 in
private theorem p1113 : Good weight ⟨73,17,2808386,767766062⟩ := join_good p1111 p1112

set_option maxRecDepth 30000 in
private theorem p1114 : Good weight ⟨74,17,97666638,820259467⟩ := move_good p1018 74

set_option maxRecDepth 30000 in
private theorem p1115 : Good weight ⟨74,17,2808386,820259467⟩ := join_good p1113 p1114

set_option maxRecDepth 30000 in
private theorem p1116 : Good weight ⟨75,17,105760604,879826917⟩ := move_good p1020 75

set_option maxRecDepth 30000 in
private theorem p1117 : Good weight ⟨75,17,2808386,879826917⟩ := join_good p1115 p1116

set_option maxRecDepth 30000 in
private theorem p1118 : Good weight ⟨76,17,109995457,927726336⟩ := move_good p1022 76

set_option maxRecDepth 30000 in
private theorem p1119 : Good weight ⟨76,17,2808386,927726336⟩ := join_good p1117 p1118

set_option maxRecDepth 30000 in
private theorem p1120 : Good weight ⟨77,17,118853671,985873036⟩ := move_good p1024 77

set_option maxRecDepth 30000 in
private theorem p1121 : Good weight ⟨77,17,2808386,985873036⟩ := join_good p1119 p1120

set_option maxRecDepth 30000 in
private theorem p1122 : Good weight ⟨78,17,130681720,1061894786⟩ := move_good p1026 78

set_option maxRecDepth 30000 in
private theorem p1123 : Good weight ⟨78,17,2808386,1061894786⟩ := join_good p1121 p1122

set_option maxRecDepth 30000 in
private theorem p1124 : Good weight ⟨30,18,3348948,6333257⟩ := by
  have eq : flip weight ⟨30,12,1664574,4648883⟩ = ⟨30,18,3348948,6333257⟩ := by decide +kernel
  exact eq ▸ flip_good p4

set_option maxRecDepth 30000 in
private theorem p1125 : Good weight ⟨31,18,4363807,7927782⟩ := move_good p1027 31

set_option maxRecDepth 30000 in
private theorem p1126 : Good weight ⟨31,18,3348948,7927782⟩ := join_good p1124 p1125

set_option maxRecDepth 30000 in
private theorem p1127 : Good weight ⟨32,18,4862071,9869016⟩ := move_good p1029 32

set_option maxRecDepth 30000 in
private theorem p1128 : Good weight ⟨32,18,3348948,9869016⟩ := join_good p1126 p1127

set_option maxRecDepth 30000 in
private theorem p1129 : Good weight ⟨33,18,4974576,11752689⟩ := move_good p1031 33

set_option maxRecDepth 30000 in
private theorem p1130 : Good weight ⟨33,18,3348948,11752689⟩ := join_good p1128 p1129

set_option maxRecDepth 30000 in
private theorem p1131 : Good weight ⟨34,18,5339941,14046565⟩ := move_good p1033 34

set_option maxRecDepth 30000 in
private theorem p1132 : Good weight ⟨34,18,3348948,14046565⟩ := join_good p1130 p1131

set_option maxRecDepth 30000 in
private theorem p1133 : Good weight ⟨35,18,5749685,16437595⟩ := move_good p1035 35

set_option maxRecDepth 30000 in
private theorem p1134 : Good weight ⟨35,18,3348948,16437595⟩ := join_good p1132 p1133

set_option maxRecDepth 30000 in
private theorem p1135 : Good weight ⟨36,18,6049204,19137851⟩ := move_good p1037 36

set_option maxRecDepth 30000 in
private theorem p1136 : Good weight ⟨36,18,3348948,19137851⟩ := join_good p1134 p1135

set_option maxRecDepth 30000 in
private theorem p1137 : Good weight ⟨37,18,6540657,22075488⟩ := move_good p1039 37

set_option maxRecDepth 30000 in
private theorem p1138 : Good weight ⟨37,18,3348948,22075488⟩ := join_good p1136 p1137

set_option maxRecDepth 30000 in
private theorem p1139 : Good weight ⟨38,18,7085993,25283571⟩ := move_good p1041 38

set_option maxRecDepth 30000 in
private theorem p1140 : Good weight ⟨38,18,3348948,25283571⟩ := join_good p1138 p1139

set_option maxRecDepth 30000 in
private theorem p1141 : Good weight ⟨39,18,7280399,28080392⟩ := move_good p1043 39

set_option maxRecDepth 30000 in
private theorem p1142 : Good weight ⟨39,18,3348948,28080392⟩ := join_good p1140 p1141

set_option maxRecDepth 30000 in
private theorem p1143 : Good weight ⟨40,18,8353650,31589862⟩ := move_good p1045 40

set_option maxRecDepth 30000 in
private theorem p1144 : Good weight ⟨40,18,3348948,31589862⟩ := join_good p1142 p1143

set_option maxRecDepth 30000 in
private theorem p1145 : Good weight ⟨41,18,8589586,35306752⟩ := move_good p1047 41

set_option maxRecDepth 30000 in
private theorem p1146 : Good weight ⟨41,18,3348948,35306752⟩ := join_good p1144 p1145

set_option maxRecDepth 30000 in
private theorem p1147 : Good weight ⟨42,18,9083963,39029857⟩ := move_good p1049 42

set_option maxRecDepth 30000 in
private theorem p1148 : Good weight ⟨42,18,3348948,39029857⟩ := join_good p1146 p1147

set_option maxRecDepth 30000 in
private theorem p1149 : Good weight ⟨43,18,9342716,42494110⟩ := move_good p1051 43

set_option maxRecDepth 30000 in
private theorem p1150 : Good weight ⟨43,18,3348948,42494110⟩ := join_good p1148 p1149

set_option maxRecDepth 30000 in
private theorem p1151 : Good weight ⟨44,18,11067217,47542047⟩ := move_good p1053 44

set_option maxRecDepth 30000 in
private theorem p1152 : Good weight ⟨44,18,3348948,47542047⟩ := join_good p1150 p1151

set_option maxRecDepth 30000 in
private theorem p1153 : Good weight ⟨45,18,13112442,53668249⟩ := move_good p1055 45

set_option maxRecDepth 30000 in
private theorem p1154 : Good weight ⟨45,18,3348948,53668249⟩ := join_good p1152 p1153

set_option maxRecDepth 30000 in
private theorem p1155 : Good weight ⟨46,18,13871877,60998570⟩ := move_good p1057 46

set_option maxRecDepth 30000 in
private theorem p1156 : Good weight ⟨46,18,3348948,60998570⟩ := join_good p1154 p1155

set_option maxRecDepth 30000 in
private theorem p1157 : Good weight ⟨47,18,14266963,67098065⟩ := move_good p1059 47

set_option maxRecDepth 30000 in
private theorem p1158 : Good weight ⟨47,18,3348948,67098065⟩ := join_good p1156 p1157

set_option maxRecDepth 30000 in
private theorem p1159 : Good weight ⟨48,18,15088784,74441227⟩ := move_good p1061 48

set_option maxRecDepth 30000 in
private theorem p1160 : Good weight ⟨48,18,3348948,74441227⟩ := join_good p1158 p1159

set_option maxRecDepth 30000 in
private theorem p1161 : Good weight ⟨49,18,16403422,82212575⟩ := move_good p1063 49

set_option maxRecDepth 30000 in
private theorem p1162 : Good weight ⟨49,18,3348948,82212575⟩ := join_good p1160 p1161

set_option maxRecDepth 30000 in
private theorem p1163 : Good weight ⟨50,18,16864230,111374332⟩ := move_good p1065 50

set_option maxRecDepth 30000 in
private theorem p1164 : Good weight ⟨50,18,3348948,111374332⟩ := join_good p1162 p1163

set_option maxRecDepth 30000 in
private theorem p1165 : Good weight ⟨51,18,19346411,123878431⟩ := move_good p1067 51

set_option maxRecDepth 30000 in
private theorem p1166 : Good weight ⟨51,18,3348948,123878431⟩ := join_good p1164 p1165

set_option maxRecDepth 30000 in
private theorem p1167 : Good weight ⟨52,18,20985346,136978661⟩ := move_good p1069 52

set_option maxRecDepth 30000 in
private theorem p1168 : Good weight ⟨52,18,3348948,136978661⟩ := join_good p1166 p1167

set_option maxRecDepth 30000 in
private theorem p1169 : Good weight ⟨53,18,22743180,150480615⟩ := move_good p1071 53

set_option maxRecDepth 30000 in
private theorem p1170 : Good weight ⟨53,18,3348948,150480615⟩ := join_good p1168 p1169

set_option maxRecDepth 30000 in
private theorem p1171 : Good weight ⟨54,18,24625529,166896899⟩ := move_good p1073 54

set_option maxRecDepth 30000 in
private theorem p1172 : Good weight ⟨54,18,3348948,166896899⟩ := join_good p1170 p1171

set_option maxRecDepth 30000 in
private theorem p1173 : Good weight ⟨55,18,25281638,182722380⟩ := move_good p1075 55

set_option maxRecDepth 30000 in
private theorem p1174 : Good weight ⟨55,18,3348948,182722380⟩ := join_good p1172 p1173

set_option maxRecDepth 30000 in
private theorem p1175 : Good weight ⟨56,18,27338967,199200622⟩ := move_good p1077 56

set_option maxRecDepth 30000 in
private theorem p1176 : Good weight ⟨56,18,3348948,199200622⟩ := join_good p1174 p1175

set_option maxRecDepth 30000 in
private theorem p1177 : Good weight ⟨57,18,28786884,217702272⟩ := move_good p1079 57

set_option maxRecDepth 30000 in
private theorem p1178 : Good weight ⟨57,18,3348948,217702272⟩ := join_good p1176 p1177

set_option maxRecDepth 30000 in
private theorem p1179 : Good weight ⟨58,18,29534419,235488132⟩ := move_good p1081 58

set_option maxRecDepth 30000 in
private theorem p1180 : Good weight ⟨58,18,3348948,235488132⟩ := join_good p1178 p1179

set_option maxRecDepth 30000 in
private theorem p1181 : Good weight ⟨59,18,33516931,254351873⟩ := move_good p1083 59

set_option maxRecDepth 30000 in
private theorem p1182 : Good weight ⟨59,18,3348948,254351873⟩ := join_good p1180 p1181

set_option maxRecDepth 30000 in
private theorem p1183 : Good weight ⟨60,18,39820361,282299496⟩ := move_good p1085 60

set_option maxRecDepth 30000 in
private theorem p1184 : Good weight ⟨60,18,3348948,282299496⟩ := join_good p1182 p1183

set_option maxRecDepth 30000 in
private theorem p1185 : Good weight ⟨61,18,41787352,308080914⟩ := move_good p1087 61

set_option maxRecDepth 30000 in
private theorem p1186 : Good weight ⟨61,18,3348948,308080914⟩ := join_good p1184 p1185

set_option maxRecDepth 30000 in
private theorem p1187 : Good weight ⟨62,18,42799740,335342022⟩ := move_good p1089 62

set_option maxRecDepth 30000 in
private theorem p1188 : Good weight ⟨62,18,3348948,335342022⟩ := join_good p1186 p1187

set_option maxRecDepth 30000 in
private theorem p1189 : Good weight ⟨63,18,44883549,361762185⟩ := move_good p1091 63

set_option maxRecDepth 30000 in
private theorem p1190 : Good weight ⟨63,18,3348948,361762185⟩ := join_good p1188 p1189

set_option maxRecDepth 30000 in
private theorem p1191 : Good weight ⟨64,18,52823439,397507983⟩ := move_good p1093 64

set_option maxRecDepth 30000 in
private theorem p1192 : Good weight ⟨64,18,3348948,397507983⟩ := join_good p1190 p1191

set_option maxRecDepth 30000 in
private theorem p1193 : Good weight ⟨65,18,56549710,435045492⟩ := move_good p1095 65

set_option maxRecDepth 30000 in
private theorem p1194 : Good weight ⟨65,18,3348948,435045492⟩ := join_good p1192 p1193

set_option maxRecDepth 30000 in
private theorem p1195 : Good weight ⟨66,18,63218083,476181065⟩ := move_good p1097 66

set_option maxRecDepth 30000 in
private theorem p1196 : Good weight ⟨66,18,3348948,476181065⟩ := join_good p1194 p1195

set_option maxRecDepth 30000 in
private theorem p1197 : Good weight ⟨67,18,64622901,518914390⟩ := move_good p1099 67

set_option maxRecDepth 30000 in
private theorem p1198 : Good weight ⟨67,18,3348948,518914390⟩ := join_good p1196 p1197

set_option maxRecDepth 30000 in
private theorem p1199 : Good weight ⟨68,18,67505898,558980545⟩ := move_good p1101 68

set_option maxRecDepth 30000 in
private theorem p1200 : Good weight ⟨68,18,3348948,558980545⟩ := join_good p1198 p1199

set_option maxRecDepth 30000 in
private theorem p1201 : Good weight ⟨69,18,72018020,604894491⟩ := move_good p1103 69

set_option maxRecDepth 30000 in
private theorem p1202 : Good weight ⟨69,18,3348948,604894491⟩ := join_good p1200 p1201

set_option maxRecDepth 30000 in
private theorem p1203 : Good weight ⟨70,18,78396414,655475763⟩ := move_good p1105 70

set_option maxRecDepth 30000 in
private theorem p1204 : Good weight ⟨70,18,3348948,655475763⟩ := join_good p1202 p1203

set_option maxRecDepth 30000 in
private theorem p1205 : Good weight ⟨71,18,83462047,701521849⟩ := move_good p1107 71

set_option maxRecDepth 30000 in
private theorem p1206 : Good weight ⟨71,18,3348948,701521849⟩ := join_good p1204 p1205

set_option maxRecDepth 30000 in
private theorem p1207 : Good weight ⟨72,18,88778123,757568241⟩ := move_good p1109 72

set_option maxRecDepth 30000 in
private theorem p1208 : Good weight ⟨72,18,3348948,757568241⟩ := join_good p1206 p1207

set_option maxRecDepth 30000 in
private theorem p1209 : Good weight ⟨73,18,92465314,808399910⟩ := move_good p1111 73

set_option maxRecDepth 30000 in
private theorem p1210 : Good weight ⟨73,18,3348948,808399910⟩ := join_good p1208 p1209

set_option maxRecDepth 30000 in
private theorem p1211 : Good weight ⟨74,18,98216907,863174583⟩ := move_good p1113 74

set_option maxRecDepth 30000 in
private theorem p1212 : Good weight ⟨74,18,3348948,863174583⟩ := join_good p1210 p1211

set_option maxRecDepth 30000 in
private theorem p1213 : Good weight ⟨75,18,106310873,923761954⟩ := move_good p1115 75

set_option maxRecDepth 30000 in
private theorem p1214 : Good weight ⟨75,18,3348948,923761954⟩ := join_good p1212 p1213

set_option maxRecDepth 30000 in
private theorem p1215 : Good weight ⟨76,18,110545726,987564257⟩ := move_good p1117 76

set_option maxRecDepth 30000 in
private theorem p1216 : Good weight ⟨76,18,3348948,987564257⟩ := join_good p1214 p1215

set_option maxRecDepth 30000 in
private theorem p1217 : Good weight ⟨77,18,119403940,1044321890⟩ := move_good p1119 77

set_option maxRecDepth 30000 in
private theorem p1218 : Good weight ⟨77,18,3348948,1044321890⟩ := join_good p1216 p1217

set_option maxRecDepth 30000 in
private theorem p1219 : Good weight ⟨78,18,131231989,1114296639⟩ := move_good p1121 78

set_option maxRecDepth 30000 in
private theorem p1220 : Good weight ⟨78,18,3348948,1114296639⟩ := join_good p1218 p1219

set_option maxRecDepth 30000 in
private theorem p1221 : Good weight ⟨79,18,133701603,1192788003⟩ := move_good p1123 79

set_option maxRecDepth 30000 in
private theorem p1222 : Good weight ⟨79,18,3348948,1192788003⟩ := join_good p1220 p1221

set_option maxRecDepth 30000 in
private theorem p1223 : Good weight ⟨30,19,4143582,6200857⟩ := by
  have eq : flip weight ⟨30,11,1796974,3854249⟩ = ⟨30,19,4143582,6200857⟩ := by decide +kernel
  exact eq ▸ flip_good p9

set_option maxRecDepth 30000 in
private theorem p1224 : Good weight ⟨31,19,4904369,7888678⟩ := move_good p1124 31

set_option maxRecDepth 30000 in
private theorem p1225 : Good weight ⟨31,19,4143582,7888678⟩ := join_good p1223 p1224

set_option maxRecDepth 30000 in
private theorem p1226 : Good weight ⟨32,19,5402633,9981467⟩ := move_good p1126 32

set_option maxRecDepth 30000 in
private theorem p1227 : Good weight ⟨32,19,4143582,9981467⟩ := join_good p1225 p1226

set_option maxRecDepth 30000 in
private theorem p1228 : Good weight ⟨33,19,5515138,12035206⟩ := move_good p1128 33

set_option maxRecDepth 30000 in
private theorem p1229 : Good weight ⟨33,19,4143582,12035206⟩ := join_good p1227 p1228

set_option maxRecDepth 30000 in
private theorem p1230 : Good weight ⟨34,19,5880503,14284244⟩ := move_good p1130 34

set_option maxRecDepth 30000 in
private theorem p1231 : Good weight ⟨34,19,4143582,14284244⟩ := join_good p1229 p1230

set_option maxRecDepth 30000 in
private theorem p1232 : Good weight ⟨35,19,6290247,16987864⟩ := move_good p1132 35

set_option maxRecDepth 30000 in
private theorem p1233 : Good weight ⟨35,19,4143582,16987864⟩ := join_good p1231 p1232

set_option maxRecDepth 30000 in
private theorem p1234 : Good weight ⟨36,19,6589766,19678413⟩ := move_good p1134 36

set_option maxRecDepth 30000 in
private theorem p1235 : Good weight ⟨36,19,4143582,19678413⟩ := join_good p1233 p1234

set_option maxRecDepth 30000 in
private theorem p1236 : Good weight ⟨37,19,7081219,22870122⟩ := move_good p1136 37

set_option maxRecDepth 30000 in
private theorem p1237 : Good weight ⟨37,19,4143582,22870122⟩ := join_good p1235 p1236

set_option maxRecDepth 30000 in
private theorem p1238 : Good weight ⟨38,19,7626555,26353095⟩ := move_good p1138 38

set_option maxRecDepth 30000 in
private theorem p1239 : Good weight ⟨38,19,4143582,26353095⟩ := join_good p1237 p1238

set_option maxRecDepth 30000 in
private theorem p1240 : Good weight ⟨39,19,7820961,29755584⟩ := move_good p1140 39

set_option maxRecDepth 30000 in
private theorem p1241 : Good weight ⟨39,19,4143582,29755584⟩ := join_good p1239 p1240

set_option maxRecDepth 30000 in
private theorem p1242 : Good weight ⟨40,19,8894212,33625656⟩ := move_good p1142 40

set_option maxRecDepth 30000 in
private theorem p1243 : Good weight ⟨40,19,4143582,33625656⟩ := join_good p1241 p1242

set_option maxRecDepth 30000 in
private theorem p1244 : Good weight ⟨41,19,9130148,37371062⟩ := move_good p1144 41

set_option maxRecDepth 30000 in
private theorem p1245 : Good weight ⟨41,19,4143582,37371062⟩ := join_good p1243 p1244

set_option maxRecDepth 30000 in
private theorem p1246 : Good weight ⟨42,19,9624525,41582329⟩ := move_good p1146 42

set_option maxRecDepth 30000 in
private theorem p1247 : Good weight ⟨42,19,4143582,41582329⟩ := join_good p1245 p1246

set_option maxRecDepth 30000 in
private theorem p1248 : Good weight ⟨43,19,9883278,45564187⟩ := move_good p1148 43

set_option maxRecDepth 30000 in
private theorem p1249 : Good weight ⟨43,19,4143582,45564187⟩ := join_good p1247 p1248

set_option maxRecDepth 30000 in
private theorem p1250 : Good weight ⟨44,19,11607779,50752941⟩ := move_good p1150 44

set_option maxRecDepth 30000 in
private theorem p1251 : Good weight ⟨44,19,4143582,50752941⟩ := join_good p1249 p1250

set_option maxRecDepth 30000 in
private theorem p1252 : Good weight ⟨45,19,13653004,57846103⟩ := move_good p1152 45

set_option maxRecDepth 30000 in
private theorem p1253 : Good weight ⟨45,19,4143582,57846103⟩ := join_good p1251 p1252

set_option maxRecDepth 30000 in
private theorem p1254 : Good weight ⟨46,19,14412439,64731740⟩ := move_good p1154 46

set_option maxRecDepth 30000 in
private theorem p1255 : Good weight ⟨46,19,4143582,64731740⟩ := join_good p1253 p1254

set_option maxRecDepth 30000 in
private theorem p1256 : Good weight ⟨47,19,14807525,72457147⟩ := move_good p1156 47

set_option maxRecDepth 30000 in
private theorem p1257 : Good weight ⟨47,19,4143582,72457147⟩ := join_good p1255 p1256

set_option maxRecDepth 30000 in
private theorem p1258 : Good weight ⟨48,19,15629346,79378463⟩ := move_good p1158 48

set_option maxRecDepth 30000 in
private theorem p1259 : Good weight ⟨48,19,4143582,79378463⟩ := join_good p1257 p1258

set_option maxRecDepth 30000 in
private theorem p1260 : Good weight ⟨49,19,16943984,88036263⟩ := move_good p1160 49

set_option maxRecDepth 30000 in
private theorem p1261 : Good weight ⟨49,19,4143582,88036263⟩ := join_good p1259 p1260

set_option maxRecDepth 30000 in
private theorem p1262 : Good weight ⟨50,19,17404792,96268419⟩ := move_good p1162 50

set_option maxRecDepth 30000 in
private theorem p1263 : Good weight ⟨50,19,4143582,96268419⟩ := join_good p1261 p1262

set_option maxRecDepth 30000 in
private theorem p1264 : Good weight ⟨51,19,19886973,127912357⟩ := move_good p1164 51

set_option maxRecDepth 30000 in
private theorem p1265 : Good weight ⟨51,19,4143582,127912357⟩ := join_good p1263 p1264

set_option maxRecDepth 30000 in
private theorem p1266 : Good weight ⟨52,19,21525908,142055391⟩ := move_good p1166 52

set_option maxRecDepth 30000 in
private theorem p1267 : Good weight ⟨52,19,4143582,142055391⟩ := join_good p1265 p1266

set_option maxRecDepth 30000 in
private theorem p1268 : Good weight ⟨53,19,23283742,156913455⟩ := move_good p1168 53

set_option maxRecDepth 30000 in
private theorem p1269 : Good weight ⟨53,19,4143582,156913455⟩ := join_good p1267 p1268

set_option maxRecDepth 30000 in
private theorem p1270 : Good weight ⟨54,19,25166091,172297758⟩ := move_good p1170 54

set_option maxRecDepth 30000 in
private theorem p1271 : Good weight ⟨54,19,4143582,172297758⟩ := join_good p1269 p1270

set_option maxRecDepth 30000 in
private theorem p1272 : Good weight ⟨55,19,25822200,189370151⟩ := move_good p1172 55

set_option maxRecDepth 30000 in
private theorem p1273 : Good weight ⟨55,19,4143582,189370151⟩ := join_good p1271 p1272

set_option maxRecDepth 30000 in
private theorem p1274 : Good weight ⟨56,19,27879529,207252961⟩ := move_good p1174 56

set_option maxRecDepth 30000 in
private theorem p1275 : Good weight ⟨56,19,4143582,207252961⟩ := join_good p1273 p1274

set_option maxRecDepth 30000 in
private theorem p1276 : Good weight ⟨57,19,29327446,225179120⟩ := move_good p1176 57

set_option maxRecDepth 30000 in
private theorem p1277 : Good weight ⟨57,19,4143582,225179120⟩ := join_good p1275 p1276

set_option maxRecDepth 30000 in
private theorem p1278 : Good weight ⟨58,19,30074981,244428305⟩ := move_good p1178 58

set_option maxRecDepth 30000 in
private theorem p1279 : Good weight ⟨58,19,4143582,244428305⟩ := join_good p1277 p1278

set_option maxRecDepth 30000 in
private theorem p1280 : Good weight ⟨59,19,34057493,266196677⟩ := move_good p1180 59

set_option maxRecDepth 30000 in
private theorem p1281 : Good weight ⟨59,19,4143582,266196677⟩ := join_good p1279 p1280

set_option maxRecDepth 30000 in
private theorem p1282 : Good weight ⟨60,19,40360923,291363848⟩ := move_good p1182 60

set_option maxRecDepth 30000 in
private theorem p1283 : Good weight ⟨60,19,4143582,291363848⟩ := join_good p1281 p1282

set_option maxRecDepth 30000 in
private theorem p1284 : Good weight ⟨61,19,42327914,321278462⟩ := move_good p1184 61

set_option maxRecDepth 30000 in
private theorem p1285 : Good weight ⟨61,19,4143582,321278462⟩ := join_good p1283 p1284

set_option maxRecDepth 30000 in
private theorem p1286 : Good weight ⟨62,19,43340302,348072268⟩ := move_good p1186 62

set_option maxRecDepth 30000 in
private theorem p1287 : Good weight ⟨62,19,4143582,348072268⟩ := join_good p1285 p1286

set_option maxRecDepth 30000 in
private theorem p1288 : Good weight ⟨63,19,45424111,377417185⟩ := move_good p1188 63

set_option maxRecDepth 30000 in
private theorem p1289 : Good weight ⟨63,19,4143582,377417185⟩ := join_good p1287 p1288

set_option maxRecDepth 30000 in
private theorem p1290 : Good weight ⟨64,19,53364001,411777238⟩ := move_good p1190 64

set_option maxRecDepth 30000 in
private theorem p1291 : Good weight ⟨64,19,4143582,411777238⟩ := join_good p1289 p1290

set_option maxRecDepth 30000 in
private theorem p1292 : Good weight ⟨65,19,57090272,451249307⟩ := move_good p1192 65

set_option maxRecDepth 30000 in
private theorem p1293 : Good weight ⟨65,19,4143582,451249307⟩ := join_good p1291 p1292

set_option maxRecDepth 30000 in
private theorem p1294 : Good weight ⟨66,19,63758645,495455189⟩ := move_good p1194 66

set_option maxRecDepth 30000 in
private theorem p1295 : Good weight ⟨66,19,4143582,495455189⟩ := join_good p1293 p1294

set_option maxRecDepth 30000 in
private theorem p1296 : Good weight ⟨67,19,65163463,537995580⟩ := move_good p1196 67

set_option maxRecDepth 30000 in
private theorem p1297 : Good weight ⟨67,19,4143582,537995580⟩ := join_good p1295 p1296

set_option maxRecDepth 30000 in
private theorem p1298 : Good weight ⟨68,19,68046460,583611902⟩ := move_good p1198 68

set_option maxRecDepth 30000 in
private theorem p1299 : Good weight ⟨68,19,4143582,583611902⟩ := join_good p1297 p1298

set_option maxRecDepth 30000 in
private theorem p1300 : Good weight ⟨69,19,72558582,628190179⟩ := move_good p1200 69

set_option maxRecDepth 30000 in
private theorem p1301 : Good weight ⟨69,19,4143582,628190179⟩ := join_good p1299 p1300

set_option maxRecDepth 30000 in
private theorem p1302 : Good weight ⟨70,19,78936976,680482519⟩ := move_good p1202 70

set_option maxRecDepth 30000 in
private theorem p1303 : Good weight ⟨70,19,4143582,680482519⟩ := join_good p1301 p1302

set_option maxRecDepth 30000 in
private theorem p1304 : Good weight ⟨71,19,84002609,736129424⟩ := move_good p1204 71

set_option maxRecDepth 30000 in
private theorem p1305 : Good weight ⟨71,19,4143582,736129424⟩ := join_good p1303 p1304

set_option maxRecDepth 30000 in
private theorem p1306 : Good weight ⟨72,19,89318685,787491586⟩ := move_good p1206 72

set_option maxRecDepth 30000 in
private theorem p1307 : Good weight ⟨72,19,4143582,787491586⟩ := join_good p1305 p1306

set_option maxRecDepth 30000 in
private theorem p1308 : Good weight ⟨73,19,93005876,847225169⟩ := move_good p1208 73

set_option maxRecDepth 30000 in
private theorem p1309 : Good weight ⟨73,19,4143582,847225169⟩ := join_good p1307 p1308

set_option maxRecDepth 30000 in
private theorem p1310 : Good weight ⟨74,19,98757469,903808431⟩ := move_good p1210 74

set_option maxRecDepth 30000 in
private theorem p1311 : Good weight ⟨74,19,4143582,903808431⟩ := join_good p1309 p1310

set_option maxRecDepth 30000 in
private theorem p1312 : Good weight ⟨75,19,106851435,966677070⟩ := move_good p1212 75

set_option maxRecDepth 30000 in
private theorem p1313 : Good weight ⟨75,19,4143582,966677070⟩ := join_good p1311 p1312

set_option maxRecDepth 30000 in
private theorem p1314 : Good weight ⟨76,19,111086288,1031499294⟩ := move_good p1214 76

set_option maxRecDepth 30000 in
private theorem p1315 : Good weight ⟨76,19,4143582,1031499294⟩ := join_good p1313 p1314

set_option maxRecDepth 30000 in
private theorem p1316 : Good weight ⟨77,19,119944502,1104159811⟩ := move_good p1216 77

set_option maxRecDepth 30000 in
private theorem p1317 : Good weight ⟨77,19,4143582,1104159811⟩ := join_good p1315 p1316

set_option maxRecDepth 30000 in
private theorem p1318 : Good weight ⟨78,19,131772551,1172745493⟩ := move_good p1218 78

set_option maxRecDepth 30000 in
private theorem p1319 : Good weight ⟨78,19,4143582,1172745493⟩ := join_good p1317 p1318

set_option maxRecDepth 30000 in
private theorem p1320 : Good weight ⟨79,19,134242165,1245189856⟩ := move_good p1220 79

set_option maxRecDepth 30000 in
private theorem p1321 : Good weight ⟨79,19,4143582,1245189856⟩ := join_good p1319 p1320

set_option maxRecDepth 30000 in
private theorem p1322 : Good weight ⟨80,19,147128736,1336567791⟩ := move_good p1222 80

set_option maxRecDepth 30000 in
private theorem p1323 : Good weight ⟨80,19,4143582,1336567791⟩ := join_good p1321 p1322

set_option maxRecDepth 30000 in
private theorem p1324 : Good weight ⟨30,20,5213106,5226233⟩ := by
  have eq : flip weight ⟨30,10,2771598,2784725⟩ = ⟨30,20,5213106,5226233⟩ := by decide +kernel
  exact eq ▸ flip_good p43

set_option maxRecDepth 30000 in
private theorem p1325 : Good weight ⟨30,19,3669612,3676760⟩ := by
  have eq : flip weight ⟨30,11,4321071,4328219⟩ = ⟨30,19,3669612,3676760⟩ := by decide +kernel
  exact eq ▸ flip_good p42

set_option maxRecDepth 30000 in
private theorem p1326 : Good weight ⟨31,20,5225033,5232181⟩ := move_good p1325 31

set_option maxRecDepth 30000 in
private theorem p1327 : Good weight ⟨30,20,5226235,5234021⟩ := by
  have eq : flip weight ⟨30,10,2763810,2771596⟩ = ⟨30,20,5226235,5234021⟩ := by decide +kernel
  exact eq ▸ flip_good p40

set_option maxRecDepth 30000 in
private theorem p1328 : Good weight ⟨30,19,3676762,3678908⟩ := by
  have eq : flip weight ⟨30,11,4318923,4321069⟩ = ⟨30,19,3676762,3678908⟩ := by decide +kernel
  exact eq ▸ flip_good p39

set_option maxRecDepth 30000 in
private theorem p1329 : Good weight ⟨31,20,5232183,5234329⟩ := move_good p1328 31

set_option maxRecDepth 30000 in
private theorem p1330 : Good weight ⟨30,20,5234023,5269395⟩ := by
  have eq : flip weight ⟨30,10,2728436,2763808⟩ = ⟨30,20,5234023,5269395⟩ := by decide +kernel
  exact eq ▸ flip_good p37

set_option maxRecDepth 30000 in
private theorem p1331 : Good weight ⟨30,19,3712815,3719352⟩ := by
  have eq : flip weight ⟨30,11,4278479,4285016⟩ = ⟨30,19,3712815,3719352⟩ := by decide +kernel
  exact eq ▸ flip_good p36

set_option maxRecDepth 30000 in
private theorem p1332 : Good weight ⟨31,20,5268236,5274773⟩ := move_good p1331 31

set_option maxRecDepth 30000 in
private theorem p1333 : Good weight ⟨30,20,5269397,5277126⟩ := by
  have eq : flip weight ⟨30,10,2720705,2728434⟩ = ⟨30,20,5269397,5277126⟩ := by decide +kernel
  exact eq ▸ flip_good p34

set_option maxRecDepth 30000 in
private theorem p1334 : Good weight ⟨30,19,3720368,3727685⟩ := by
  have eq : flip weight ⟨30,11,4270146,4277463⟩ = ⟨30,19,3720368,3727685⟩ := by decide +kernel
  exact eq ▸ flip_good p33

set_option maxRecDepth 30000 in
private theorem p1335 : Good weight ⟨31,20,5275789,5283106⟩ := move_good p1334 31

set_option maxRecDepth 30000 in
private theorem p1336 : Good weight ⟨30,20,5277128,5296408⟩ := by
  have eq : flip weight ⟨30,10,2701423,2720703⟩ = ⟨30,20,5277128,5296408⟩ := by decide +kernel
  exact eq ▸ flip_good p31

set_option maxRecDepth 30000 in
private theorem p1337 : Good weight ⟨30,19,3730976,3746888⟩ := by
  have eq : flip weight ⟨30,11,4250943,4266855⟩ = ⟨30,19,3730976,3746888⟩ := by decide +kernel
  exact eq ▸ flip_good p30

set_option maxRecDepth 30000 in
private theorem p1338 : Good weight ⟨31,20,5286397,5302309⟩ := move_good p1337 31

set_option maxRecDepth 30000 in
private theorem p1339 : Good weight ⟨30,20,5296410,5314984⟩ := by
  have eq : flip weight ⟨30,10,2682847,2701421⟩ = ⟨30,20,5296410,5314984⟩ := by decide +kernel
  exact eq ▸ flip_good p28

set_option maxRecDepth 30000 in
private theorem p1340 : Good weight ⟨30,19,3758421,3761982⟩ := by
  have eq : flip weight ⟨30,11,4235849,4239410⟩ = ⟨30,19,3758421,3761982⟩ := by decide +kernel
  exact eq ▸ flip_good p27

set_option maxRecDepth 30000 in
private theorem p1341 : Good weight ⟨31,20,5313842,5317403⟩ := move_good p1340 31

set_option maxRecDepth 30000 in
private theorem p1342 : Good weight ⟨30,20,5314986,5331767⟩ := by
  have eq : flip weight ⟨30,10,2666064,2682845⟩ = ⟨30,20,5314986,5331767⟩ := by decide +kernel
  exact eq ▸ flip_good p25

set_option maxRecDepth 30000 in
private theorem p1343 : Good weight ⟨30,19,3772108,3782336⟩ := by
  have eq : flip weight ⟨30,11,4215495,4225723⟩ = ⟨30,19,3772108,3782336⟩ := by decide +kernel
  exact eq ▸ flip_good p24

set_option maxRecDepth 30000 in
private theorem p1344 : Good weight ⟨31,20,5327529,5337757⟩ := move_good p1343 31

set_option maxRecDepth 30000 in
private theorem p1345 : Good weight ⟨30,20,5332877,5362799⟩ := by
  have eq : flip weight ⟨30,10,2635032,2664954⟩ = ⟨30,20,5332877,5362799⟩ := by decide +kernel
  exact eq ▸ flip_good p22

set_option maxRecDepth 30000 in
private theorem p1346 : Good weight ⟨30,19,3803343,3809312⟩ := by
  have eq : flip weight ⟨30,11,4188519,4194488⟩ = ⟨30,19,3803343,3809312⟩ := by decide +kernel
  exact eq ▸ flip_good p21

set_option maxRecDepth 30000 in
private theorem p1347 : Good weight ⟨31,20,5358764,5364733⟩ := move_good p1346 31

set_option maxRecDepth 30000 in
private theorem p1348 : Good weight ⟨30,20,5362801,5512715⟩ := by
  have eq : flip weight ⟨30,10,2485116,2635030⟩ = ⟨30,20,5362801,5512715⟩ := by decide +kernel
  exact eq ▸ flip_good p19

set_option maxRecDepth 30000 in
private theorem p1349 : Good weight ⟨30,19,3871351,4143580⟩ := by
  have eq : flip weight ⟨30,11,3854251,4126480⟩ = ⟨30,19,3871351,4143580⟩ := by decide +kernel
  exact eq ▸ flip_good p18

set_option maxRecDepth 30000 in
private theorem p1350 : Good weight ⟨31,20,5426772,5699001⟩ := move_good p1349 31

set_option maxRecDepth 30000 in
private theorem p1351 : Good weight ⟨30,20,5664579,5728615⟩ := by
  have eq : flip weight ⟨30,10,2269216,2333252⟩ = ⟨30,20,5664579,5728615⟩ := by decide +kernel
  exact eq ▸ flip_good p16

set_option maxRecDepth 30000 in
private theorem p1352 : Good weight ⟨31,20,5699003,7756278⟩ := move_good p1223 31

set_option maxRecDepth 30000 in
private theorem p1353 : Good weight ⟨31,20,5213106,5232181⟩ := join_good p1324 p1326

set_option maxRecDepth 30000 in
private theorem p1354 : Good weight ⟨31,20,5213106,5234021⟩ := join_good p1353 p1327

set_option maxRecDepth 30000 in
private theorem p1355 : Good weight ⟨31,20,5213106,5234329⟩ := join_good p1354 p1329

set_option maxRecDepth 30000 in
private theorem p1356 : Good weight ⟨31,20,5213106,5269395⟩ := join_good p1355 p1330

set_option maxRecDepth 30000 in
private theorem p1357 : Good weight ⟨31,20,5213106,5274773⟩ := join_good p1356 p1332

set_option maxRecDepth 30000 in
private theorem p1358 : Good weight ⟨31,20,5213106,5277126⟩ := join_good p1357 p1333

set_option maxRecDepth 30000 in
private theorem p1359 : Good weight ⟨31,20,5213106,5283106⟩ := join_good p1358 p1335

set_option maxRecDepth 30000 in
private theorem p1360 : Good weight ⟨31,20,5213106,5296408⟩ := join_good p1359 p1336

set_option maxRecDepth 30000 in
private theorem p1361 : Good weight ⟨31,20,5213106,5302309⟩ := join_good p1360 p1338

set_option maxRecDepth 30000 in
private theorem p1362 : Good weight ⟨31,20,5213106,5314984⟩ := join_good p1361 p1339

set_option maxRecDepth 30000 in
private theorem p1363 : Good weight ⟨31,20,5213106,5317403⟩ := join_good p1362 p1341

set_option maxRecDepth 30000 in
private theorem p1364 : Good weight ⟨31,20,5213106,5331767⟩ := join_good p1363 p1342

set_option maxRecDepth 30000 in
private theorem p1365 : Good weight ⟨31,20,5213106,5337757⟩ := join_good p1364 p1344

set_option maxRecDepth 30000 in
private theorem p1366 : Good weight ⟨31,20,5213106,5362799⟩ := join_good p1365 p1345

set_option maxRecDepth 30000 in
private theorem p1367 : Good weight ⟨31,20,5213106,5364733⟩ := join_good p1366 p1347

set_option maxRecDepth 30000 in
private theorem p1368 : Good weight ⟨31,20,5213106,5512715⟩ := join_good p1367 p1348

set_option maxRecDepth 30000 in
private theorem p1369 : Good weight ⟨31,20,5213106,5699001⟩ := join_good p1368 p1350

set_option maxRecDepth 30000 in
private theorem p1370 : Good weight ⟨31,20,5213106,5728615⟩ := join_good p1369 p1351

set_option maxRecDepth 30000 in
private theorem p1371 : Good weight ⟨31,20,5213106,7756278⟩ := join_good p1370 p1352

set_option maxRecDepth 30000 in
private theorem p1372 : Good weight ⟨32,20,6197267,9942363⟩ := move_good p1225 32

set_option maxRecDepth 30000 in
private theorem p1373 : Good weight ⟨32,20,5213106,9942363⟩ := join_good p1371 p1372

set_option maxRecDepth 30000 in
private theorem p1374 : Good weight ⟨33,20,6309772,12147657⟩ := move_good p1227 33

set_option maxRecDepth 30000 in
private theorem p1375 : Good weight ⟨33,20,5213106,12147657⟩ := join_good p1373 p1374

set_option maxRecDepth 30000 in
private theorem p1376 : Good weight ⟨34,20,6675137,14566761⟩ := move_good p1229 34

set_option maxRecDepth 30000 in
private theorem p1377 : Good weight ⟨34,20,5213106,14566761⟩ := join_good p1375 p1376

set_option maxRecDepth 30000 in
private theorem p1378 : Good weight ⟨35,20,7084881,17225543⟩ := move_good p1231 35

set_option maxRecDepth 30000 in
private theorem p1379 : Good weight ⟨35,20,5213106,17225543⟩ := join_good p1377 p1378

set_option maxRecDepth 30000 in
private theorem p1380 : Good weight ⟨36,20,7384400,20228682⟩ := move_good p1233 36

set_option maxRecDepth 30000 in
private theorem p1381 : Good weight ⟨36,20,5213106,20228682⟩ := join_good p1379 p1380

set_option maxRecDepth 30000 in
private theorem p1382 : Good weight ⟨37,20,7875853,23410684⟩ := move_good p1235 37

set_option maxRecDepth 30000 in
private theorem p1383 : Good weight ⟨37,20,5213106,23410684⟩ := join_good p1381 p1382

set_option maxRecDepth 30000 in
private theorem p1384 : Good weight ⟨38,20,8421189,27147729⟩ := move_good p1237 38

set_option maxRecDepth 30000 in
private theorem p1385 : Good weight ⟨38,20,5213106,27147729⟩ := join_good p1383 p1384

set_option maxRecDepth 30000 in
private theorem p1386 : Good weight ⟨39,20,8615595,30825108⟩ := move_good p1239 39

set_option maxRecDepth 30000 in
private theorem p1387 : Good weight ⟨39,20,5213106,30825108⟩ := join_good p1385 p1386

set_option maxRecDepth 30000 in
private theorem p1388 : Good weight ⟨40,20,9688846,35300848⟩ := move_good p1241 40

set_option maxRecDepth 30000 in
private theorem p1389 : Good weight ⟨40,20,5213106,35300848⟩ := join_good p1387 p1388

set_option maxRecDepth 30000 in
private theorem p1390 : Good weight ⟨41,20,9924782,39406856⟩ := move_good p1243 41

set_option maxRecDepth 30000 in
private theorem p1391 : Good weight ⟨41,20,5213106,39406856⟩ := join_good p1389 p1390

set_option maxRecDepth 30000 in
private theorem p1392 : Good weight ⟨42,20,10419159,43646639⟩ := move_good p1245 42

set_option maxRecDepth 30000 in
private theorem p1393 : Good weight ⟨42,20,5213106,43646639⟩ := join_good p1391 p1392

set_option maxRecDepth 30000 in
private theorem p1394 : Good weight ⟨43,20,10677912,48116659⟩ := move_good p1247 43

set_option maxRecDepth 30000 in
private theorem p1395 : Good weight ⟨43,20,5213106,48116659⟩ := join_good p1393 p1394

set_option maxRecDepth 30000 in
private theorem p1396 : Good weight ⟨44,20,12402413,53823018⟩ := move_good p1249 44

set_option maxRecDepth 30000 in
private theorem p1397 : Good weight ⟨44,20,5213106,53823018⟩ := join_good p1395 p1396

set_option maxRecDepth 30000 in
private theorem p1398 : Good weight ⟨45,20,14447638,61056997⟩ := move_good p1251 45

set_option maxRecDepth 30000 in
private theorem p1399 : Good weight ⟨45,20,5213106,61056997⟩ := join_good p1397 p1398

set_option maxRecDepth 30000 in
private theorem p1400 : Good weight ⟨46,20,15207073,68909594⟩ := move_good p1253 46

set_option maxRecDepth 30000 in
private theorem p1401 : Good weight ⟨46,20,5213106,68909594⟩ := join_good p1399 p1400

set_option maxRecDepth 30000 in
private theorem p1402 : Good weight ⟨47,20,15602159,76190317⟩ := move_good p1255 47

set_option maxRecDepth 30000 in
private theorem p1403 : Good weight ⟨47,20,5213106,76190317⟩ := join_good p1401 p1402

set_option maxRecDepth 30000 in
private theorem p1404 : Good weight ⟨48,20,16423980,84737545⟩ := move_good p1257 48

set_option maxRecDepth 30000 in
private theorem p1405 : Good weight ⟨48,20,5213106,84737545⟩ := join_good p1403 p1404

set_option maxRecDepth 30000 in
private theorem p1406 : Good weight ⟨49,20,17738618,92973499⟩ := move_good p1259 49

set_option maxRecDepth 30000 in
private theorem p1407 : Good weight ⟨49,20,5213106,92973499⟩ := join_good p1405 p1406

set_option maxRecDepth 30000 in
private theorem p1408 : Good weight ⟨50,20,18199426,102092107⟩ := move_good p1261 50

set_option maxRecDepth 30000 in
private theorem p1409 : Good weight ⟨50,20,5213106,102092107⟩ := join_good p1407 p1408

set_option maxRecDepth 30000 in
private theorem p1410 : Good weight ⟨51,20,20681607,112806444⟩ := move_good p1263 51

set_option maxRecDepth 30000 in
private theorem p1411 : Good weight ⟨51,20,5213106,112806444⟩ := join_good p1409 p1410

set_option maxRecDepth 30000 in
private theorem p1412 : Good weight ⟨52,20,22320542,146089317⟩ := move_good p1265 52

set_option maxRecDepth 30000 in
private theorem p1413 : Good weight ⟨52,20,5213106,146089317⟩ := join_good p1411 p1412

set_option maxRecDepth 30000 in
private theorem p1414 : Good weight ⟨53,20,24078376,161990185⟩ := move_good p1267 53

set_option maxRecDepth 30000 in
private theorem p1415 : Good weight ⟨53,20,5213106,161990185⟩ := join_good p1413 p1414

set_option maxRecDepth 30000 in
private theorem p1416 : Good weight ⟨54,20,25960725,178730598⟩ := move_good p1269 54

set_option maxRecDepth 30000 in
private theorem p1417 : Good weight ⟨54,20,5213106,178730598⟩ := join_good p1415 p1416

set_option maxRecDepth 30000 in
private theorem p1418 : Good weight ⟨55,20,26616834,194771010⟩ := move_good p1271 55

set_option maxRecDepth 30000 in
private theorem p1419 : Good weight ⟨55,20,5213106,194771010⟩ := join_good p1417 p1418

set_option maxRecDepth 30000 in
private theorem p1420 : Good weight ⟨56,20,28674163,213900732⟩ := move_good p1273 56

set_option maxRecDepth 30000 in
private theorem p1421 : Good weight ⟨56,20,5213106,213900732⟩ := join_good p1419 p1420

set_option maxRecDepth 30000 in
private theorem p1422 : Good weight ⟨57,20,30122080,233231459⟩ := move_good p1275 57

set_option maxRecDepth 30000 in
private theorem p1423 : Good weight ⟨57,20,5213106,233231459⟩ := join_good p1421 p1422

set_option maxRecDepth 30000 in
private theorem p1424 : Good weight ⟨58,20,30869615,251905153⟩ := move_good p1277 58

set_option maxRecDepth 30000 in
private theorem p1425 : Good weight ⟨58,20,5213106,251905153⟩ := join_good p1423 p1424

set_option maxRecDepth 30000 in
private theorem p1426 : Good weight ⟨59,20,34852127,275136850⟩ := move_good p1279 59

set_option maxRecDepth 30000 in
private theorem p1427 : Good weight ⟨59,20,5213106,275136850⟩ := join_good p1425 p1426

set_option maxRecDepth 30000 in
private theorem p1428 : Good weight ⟨60,20,41155557,303208652⟩ := move_good p1281 60

set_option maxRecDepth 30000 in
private theorem p1429 : Good weight ⟨60,20,5213106,303208652⟩ := join_good p1427 p1428

set_option maxRecDepth 30000 in
private theorem p1430 : Good weight ⟨61,20,43122548,330342814⟩ := move_good p1283 61

set_option maxRecDepth 30000 in
private theorem p1431 : Good weight ⟨61,20,5213106,330342814⟩ := join_good p1429 p1430

set_option maxRecDepth 30000 in
private theorem p1432 : Good weight ⟨62,20,44134936,361269816⟩ := move_good p1285 62

set_option maxRecDepth 30000 in
private theorem p1433 : Good weight ⟨62,20,5213106,361269816⟩ := join_good p1431 p1432

set_option maxRecDepth 30000 in
private theorem p1434 : Good weight ⟨63,20,46218745,390147431⟩ := move_good p1287 63

set_option maxRecDepth 30000 in
private theorem p1435 : Good weight ⟨63,20,5213106,390147431⟩ := join_good p1433 p1434

set_option maxRecDepth 30000 in
private theorem p1436 : Good weight ⟨64,20,54158635,427432238⟩ := move_good p1289 64

set_option maxRecDepth 30000 in
private theorem p1437 : Good weight ⟨64,20,5213106,427432238⟩ := join_good p1435 p1436

set_option maxRecDepth 30000 in
private theorem p1438 : Good weight ⟨65,20,57884906,465518562⟩ := move_good p1291 65

set_option maxRecDepth 30000 in
private theorem p1439 : Good weight ⟨65,20,5213106,465518562⟩ := join_good p1437 p1438

set_option maxRecDepth 30000 in
private theorem p1440 : Good weight ⟨66,20,64553279,511659004⟩ := move_good p1293 66

set_option maxRecDepth 30000 in
private theorem p1441 : Good weight ⟨66,20,5213106,511659004⟩ := join_good p1439 p1440

set_option maxRecDepth 30000 in
private theorem p1442 : Good weight ⟨67,20,65958097,557269704⟩ := move_good p1295 67

set_option maxRecDepth 30000 in
private theorem p1443 : Good weight ⟨67,20,5213106,557269704⟩ := join_good p1441 p1442

set_option maxRecDepth 30000 in
private theorem p1444 : Good weight ⟨68,20,68841094,602693092⟩ := move_good p1297 68

set_option maxRecDepth 30000 in
private theorem p1445 : Good weight ⟨68,20,5213106,602693092⟩ := join_good p1443 p1444

set_option maxRecDepth 30000 in
private theorem p1446 : Good weight ⟨69,20,73353216,652821536⟩ := move_good p1299 69

set_option maxRecDepth 30000 in
private theorem p1447 : Good weight ⟨69,20,5213106,652821536⟩ := join_good p1445 p1446

set_option maxRecDepth 30000 in
private theorem p1448 : Good weight ⟨70,20,79731610,703778207⟩ := move_good p1301 70

set_option maxRecDepth 30000 in
private theorem p1449 : Good weight ⟨70,20,5213106,703778207⟩ := join_good p1447 p1448

set_option maxRecDepth 30000 in
private theorem p1450 : Good weight ⟨71,20,84797243,761136180⟩ := move_good p1303 71

set_option maxRecDepth 30000 in
private theorem p1451 : Good weight ⟨71,20,5213106,761136180⟩ := join_good p1449 p1450

set_option maxRecDepth 30000 in
private theorem p1452 : Good weight ⟨72,20,90113319,822099161⟩ := move_good p1305 72

set_option maxRecDepth 30000 in
private theorem p1453 : Good weight ⟨72,20,5213106,822099161⟩ := join_good p1451 p1452

set_option maxRecDepth 30000 in
private theorem p1454 : Good weight ⟨73,20,93800510,877148514⟩ := move_good p1307 73

set_option maxRecDepth 30000 in
private theorem p1455 : Good weight ⟨73,20,5213106,877148514⟩ := join_good p1453 p1454

set_option maxRecDepth 30000 in
private theorem p1456 : Good weight ⟨74,20,99552103,942633690⟩ := move_good p1309 74

set_option maxRecDepth 30000 in
private theorem p1457 : Good weight ⟨74,20,5213106,942633690⟩ := join_good p1455 p1456

set_option maxRecDepth 30000 in
private theorem p1458 : Good weight ⟨75,20,107646069,1007310918⟩ := move_good p1311 75

set_option maxRecDepth 30000 in
private theorem p1459 : Good weight ⟨75,20,5213106,1007310918⟩ := join_good p1457 p1458

set_option maxRecDepth 30000 in
private theorem p1460 : Good weight ⟨76,20,111880922,1074414410⟩ := move_good p1313 76

set_option maxRecDepth 30000 in
private theorem p1461 : Good weight ⟨76,20,5213106,1074414410⟩ := join_good p1459 p1460

set_option maxRecDepth 30000 in
private theorem p1462 : Good weight ⟨77,20,120739136,1148094848⟩ := move_good p1315 77

set_option maxRecDepth 30000 in
private theorem p1463 : Good weight ⟨77,20,5213106,1148094848⟩ := join_good p1461 p1462

set_option maxRecDepth 30000 in
private theorem p1464 : Good weight ⟨78,20,132567185,1232583414⟩ := move_good p1317 78

set_option maxRecDepth 30000 in
private theorem p1465 : Good weight ⟨78,20,5213106,1232583414⟩ := join_good p1463 p1464

set_option maxRecDepth 30000 in
private theorem p1466 : Good weight ⟨79,20,135036799,1303638710⟩ := move_good p1319 79

set_option maxRecDepth 30000 in
private theorem p1467 : Good weight ⟨79,20,5213106,1303638710⟩ := join_good p1465 p1466

set_option maxRecDepth 30000 in
private theorem p1468 : Good weight ⟨80,20,147923370,1388969644⟩ := move_good p1321 80

set_option maxRecDepth 30000 in
private theorem p1469 : Good weight ⟨80,20,5213106,1388969644⟩ := join_good p1467 p1468

set_option maxRecDepth 30000 in
private theorem p1470 : Good weight ⟨81,20,150610770,1483034979⟩ := move_good p1323 81

set_option maxRecDepth 30000 in
private theorem p1471 : Good weight ⟨81,20,5213106,1483034979⟩ := join_good p1469 p1470

set_option maxRecDepth 30000 in
private theorem p1472 : Good weight ⟨31,21,6888298,6918220⟩ := move_good p1345 31

set_option maxRecDepth 30000 in
private theorem p1473 : Good weight ⟨30,20,4853435,4876387⟩ := by
  have eq : flip weight ⟨30,10,3121444,3144396⟩ = ⟨30,20,4853435,4876387⟩ := by decide +kernel
  exact eq ▸ flip_good p97

set_option maxRecDepth 30000 in
private theorem p1474 : Good weight ⟨32,21,6907120,6930072⟩ := move_good p1473 32

set_option maxRecDepth 30000 in
private theorem p1475 : Good weight ⟨31,21,6918222,7068136⟩ := move_good p1348 31

set_option maxRecDepth 30000 in
private theorem p1476 : Good weight ⟨30,20,4999191,5032105⟩ := by
  have eq : flip weight ⟨30,10,2965726,2998640⟩ = ⟨30,20,4999191,5032105⟩ := by decide +kernel
  exact eq ▸ flip_good p94

set_option maxRecDepth 30000 in
private theorem p1477 : Good weight ⟨32,21,7052876,7085790⟩ := move_good p1476 32

set_option maxRecDepth 30000 in
private theorem p1478 : Good weight ⟨30,20,5516055,5555550⟩ := by
  have eq : flip weight ⟨30,10,2442281,2481776⟩ = ⟨30,20,5516055,5555550⟩ := by decide +kernel
  exact eq ▸ flip_good p92

set_option maxRecDepth 30000 in
private theorem p1479 : Good weight ⟨31,21,7071476,7110971⟩ := move_good p1478 31

set_option maxRecDepth 30000 in
private theorem p1480 : Good weight ⟨30,20,5055962,5061134⟩ := by
  have eq : flip weight ⟨30,10,2936697,2941869⟩ = ⟨30,20,5055962,5061134⟩ := by decide +kernel
  exact eq ▸ flip_good p89

set_option maxRecDepth 30000 in
private theorem p1481 : Good weight ⟨30,19,3504989,3508098⟩ := by
  have eq : flip weight ⟨30,11,4489733,4492842⟩ = ⟨30,19,3504989,3508098⟩ := by decide +kernel
  exact eq ▸ flip_good p88

set_option maxRecDepth 30000 in
private theorem p1482 : Good weight ⟨31,20,5060410,5063519⟩ := move_good p1481 31

set_option maxRecDepth 30000 in
private theorem p1483 : Good weight ⟨31,20,5055962,5063519⟩ := join_good p1480 p1482

set_option maxRecDepth 30000 in
private theorem p1484 : Good weight ⟨32,21,7109647,7117204⟩ := move_good p1483 32

set_option maxRecDepth 30000 in
private theorem p1485 : Good weight ⟨30,20,5555552,5595525⟩ := by
  have eq : flip weight ⟨30,10,2402306,2442279⟩ = ⟨30,20,5555552,5595525⟩ := by decide +kernel
  exact eq ▸ flip_good p86

set_option maxRecDepth 30000 in
private theorem p1486 : Good weight ⟨31,21,7110973,7150946⟩ := move_good p1485 31

set_option maxRecDepth 30000 in
private theorem p1487 : Good weight ⟨30,19,3508100,3510337⟩ := by
  have eq : flip weight ⟨30,11,4487494,4489731⟩ = ⟨30,19,3508100,3510337⟩ := by decide +kernel
  exact eq ▸ flip_good p81

set_option maxRecDepth 30000 in
private theorem p1488 : Good weight ⟨31,20,5063521,5065758⟩ := move_good p1487 31

set_option maxRecDepth 30000 in
private theorem p1489 : Good weight ⟨30,20,5064058,5084170⟩ := by
  have eq : flip weight ⟨30,10,2913661,2933773⟩ = ⟨30,20,5064058,5084170⟩ := by decide +kernel
  exact eq ▸ flip_good p79

set_option maxRecDepth 30000 in
private theorem p1490 : Good weight ⟨30,19,3527724,3530736⟩ := by
  have eq : flip weight ⟨30,11,4467095,4470107⟩ = ⟨30,19,3527724,3530736⟩ := by decide +kernel
  exact eq ▸ flip_good p78

set_option maxRecDepth 30000 in
private theorem p1491 : Good weight ⟨31,20,5083145,5086157⟩ := move_good p1490 31

set_option maxRecDepth 30000 in
private theorem p1492 : Good weight ⟨30,20,5084172,5120594⟩ := by
  have eq : flip weight ⟨30,10,2877237,2913659⟩ = ⟨30,20,5084172,5120594⟩ := by decide +kernel
  exact eq ▸ flip_good p76

set_option maxRecDepth 30000 in
private theorem p1493 : Good weight ⟨30,19,3564293,3566270⟩ := by
  have eq : flip weight ⟨30,11,4431561,4433538⟩ = ⟨30,19,3564293,3566270⟩ := by decide +kernel
  exact eq ▸ flip_good p75

set_option maxRecDepth 30000 in
private theorem p1494 : Good weight ⟨31,20,5119714,5121691⟩ := move_good p1493 31

set_option maxRecDepth 30000 in
private theorem p1495 : Good weight ⟨31,20,5063521,5084170⟩ := join_good p1488 p1489

set_option maxRecDepth 30000 in
private theorem p1496 : Good weight ⟨31,20,5063521,5086157⟩ := join_good p1495 p1491

set_option maxRecDepth 30000 in
private theorem p1497 : Good weight ⟨31,20,5063521,5120594⟩ := join_good p1496 p1492

set_option maxRecDepth 30000 in
private theorem p1498 : Good weight ⟨31,20,5063521,5121691⟩ := join_good p1497 p1494

set_option maxRecDepth 30000 in
private theorem p1499 : Good weight ⟨32,21,7117206,7175376⟩ := move_good p1498 32

set_option maxRecDepth 30000 in
private theorem p1500 : Good weight ⟨30,20,5595527,5626592⟩ := by
  have eq : flip weight ⟨30,10,2371239,2402304⟩ = ⟨30,20,5595527,5626592⟩ := by decide +kernel
  exact eq ▸ flip_good p73

set_option maxRecDepth 30000 in
private theorem p1501 : Good weight ⟨31,21,7150948,7182013⟩ := move_good p1500 31

set_option maxRecDepth 30000 in
private theorem p1502 : Good weight ⟨30,20,5122220,5202316⟩ := by
  have eq : flip weight ⟨30,10,2795515,2875611⟩ = ⟨30,20,5122220,5202316⟩ := by decide +kernel
  exact eq ▸ flip_good p71

set_option maxRecDepth 30000 in
private theorem p1503 : Good weight ⟨32,21,7175905,7256001⟩ := move_good p1502 32

set_option maxRecDepth 30000 in
private theorem p1504 : Good weight ⟨31,21,7220000,7284036⟩ := move_good p1351 31

set_option maxRecDepth 30000 in
private theorem p1505 : Good weight ⟨32,21,7266791,9809963⟩ := move_good p1371 32

set_option maxRecDepth 30000 in
private theorem p1506 : Good weight ⟨32,21,6888298,6930072⟩ := join_good p1472 p1474

set_option maxRecDepth 30000 in
private theorem p1507 : Good weight ⟨32,21,6888298,7068136⟩ := join_good p1506 p1475

set_option maxRecDepth 30000 in
private theorem p1508 : Good weight ⟨32,21,6888298,7085790⟩ := join_good p1507 p1477

set_option maxRecDepth 30000 in
private theorem p1509 : Good weight ⟨32,21,6888298,7110971⟩ := join_good p1508 p1479

set_option maxRecDepth 30000 in
private theorem p1510 : Good weight ⟨32,21,6888298,7117204⟩ := join_good p1509 p1484

set_option maxRecDepth 30000 in
private theorem p1511 : Good weight ⟨32,21,6888298,7150946⟩ := join_good p1510 p1486

set_option maxRecDepth 30000 in
private theorem p1512 : Good weight ⟨32,21,6888298,7175376⟩ := join_good p1511 p1499

set_option maxRecDepth 30000 in
private theorem p1513 : Good weight ⟨32,21,6888298,7182013⟩ := join_good p1512 p1501

set_option maxRecDepth 30000 in
private theorem p1514 : Good weight ⟨32,21,6888298,7256001⟩ := join_good p1513 p1503

set_option maxRecDepth 30000 in
private theorem p1515 : Good weight ⟨32,21,6888298,7284036⟩ := join_good p1514 p1504

set_option maxRecDepth 30000 in
private theorem p1516 : Good weight ⟨32,21,6888298,9809963⟩ := join_good p1515 p1505

set_option maxRecDepth 30000 in
private theorem p1517 : Good weight ⟨33,21,7379296,12108553⟩ := move_good p1373 33

set_option maxRecDepth 30000 in
private theorem p1518 : Good weight ⟨33,21,6888298,12108553⟩ := join_good p1516 p1517

set_option maxRecDepth 30000 in
private theorem p1519 : Good weight ⟨34,21,7744661,14679212⟩ := move_good p1375 34

set_option maxRecDepth 30000 in
private theorem p1520 : Good weight ⟨34,21,6888298,14679212⟩ := join_good p1518 p1519

set_option maxRecDepth 30000 in
private theorem p1521 : Good weight ⟨35,21,8154405,17508060⟩ := move_good p1377 35

set_option maxRecDepth 30000 in
private theorem p1522 : Good weight ⟨35,21,6888298,17508060⟩ := join_good p1520 p1521

set_option maxRecDepth 30000 in
private theorem p1523 : Good weight ⟨36,21,8453924,20466361⟩ := move_good p1379 36

set_option maxRecDepth 30000 in
private theorem p1524 : Good weight ⟨36,21,6888298,20466361⟩ := join_good p1522 p1523

set_option maxRecDepth 30000 in
private theorem p1525 : Good weight ⟨37,21,8945377,23960953⟩ := move_good p1381 37

set_option maxRecDepth 30000 in
private theorem p1526 : Good weight ⟨37,21,6888298,23960953⟩ := join_good p1524 p1525

set_option maxRecDepth 30000 in
private theorem p1527 : Good weight ⟨38,21,9490713,27688291⟩ := move_good p1383 38

set_option maxRecDepth 30000 in
private theorem p1528 : Good weight ⟨38,21,6888298,27688291⟩ := join_good p1526 p1527

set_option maxRecDepth 30000 in
private theorem p1529 : Good weight ⟨39,21,9685119,31619742⟩ := move_good p1385 39

set_option maxRecDepth 30000 in
private theorem p1530 : Good weight ⟨39,21,6888298,31619742⟩ := join_good p1528 p1529

set_option maxRecDepth 30000 in
private theorem p1531 : Good weight ⟨40,21,10758370,36370372⟩ := move_good p1387 40

set_option maxRecDepth 30000 in
private theorem p1532 : Good weight ⟨40,21,6888298,36370372⟩ := join_good p1530 p1531

set_option maxRecDepth 30000 in
private theorem p1533 : Good weight ⟨41,21,10994306,41082048⟩ := move_good p1389 41

set_option maxRecDepth 30000 in
private theorem p1534 : Good weight ⟨41,21,6888298,41082048⟩ := join_good p1532 p1533

set_option maxRecDepth 30000 in
private theorem p1535 : Good weight ⟨42,21,11488683,45682433⟩ := move_good p1391 42

set_option maxRecDepth 30000 in
private theorem p1536 : Good weight ⟨42,21,6888298,45682433⟩ := join_good p1534 p1535

set_option maxRecDepth 30000 in
private theorem p1537 : Good weight ⟨43,21,11747436,50180969⟩ := move_good p1393 43

set_option maxRecDepth 30000 in
private theorem p1538 : Good weight ⟨43,21,6888298,50180969⟩ := join_good p1536 p1537

set_option maxRecDepth 30000 in
private theorem p1539 : Good weight ⟨44,21,13471937,56375490⟩ := move_good p1395 44

set_option maxRecDepth 30000 in
private theorem p1540 : Good weight ⟨44,21,6888298,56375490⟩ := join_good p1538 p1539

set_option maxRecDepth 30000 in
private theorem p1541 : Good weight ⟨45,21,15517162,64127074⟩ := move_good p1397 45

set_option maxRecDepth 30000 in
private theorem p1542 : Good weight ⟨45,21,6888298,64127074⟩ := join_good p1540 p1541

set_option maxRecDepth 30000 in
private theorem p1543 : Good weight ⟨46,21,16276597,72120488⟩ := move_good p1399 46

set_option maxRecDepth 30000 in
private theorem p1544 : Good weight ⟨46,21,6888298,72120488⟩ := join_good p1542 p1543

set_option maxRecDepth 30000 in
private theorem p1545 : Good weight ⟨47,21,16671683,80368171⟩ := move_good p1401 47

set_option maxRecDepth 30000 in
private theorem p1546 : Good weight ⟨47,21,6888298,80368171⟩ := join_good p1544 p1545

set_option maxRecDepth 30000 in
private theorem p1547 : Good weight ⟨48,21,17493504,88470715⟩ := move_good p1403 48

set_option maxRecDepth 30000 in
private theorem p1548 : Good weight ⟨48,21,6888298,88470715⟩ := join_good p1546 p1547

set_option maxRecDepth 30000 in
private theorem p1549 : Good weight ⟨49,21,18808142,98332581⟩ := move_good p1405 49

set_option maxRecDepth 30000 in
private theorem p1550 : Good weight ⟨49,21,6888298,98332581⟩ := join_good p1548 p1549

set_option maxRecDepth 30000 in
private theorem p1551 : Good weight ⟨50,21,19268950,107029343⟩ := move_good p1407 50

set_option maxRecDepth 30000 in
private theorem p1552 : Good weight ⟨50,21,6888298,107029343⟩ := join_good p1550 p1551

set_option maxRecDepth 30000 in
private theorem p1553 : Good weight ⟨51,21,21751131,118630132⟩ := move_good p1409 51

set_option maxRecDepth 30000 in
private theorem p1554 : Good weight ⟨51,21,6888298,118630132⟩ := join_good p1552 p1553

set_option maxRecDepth 30000 in
private theorem p1555 : Good weight ⟨52,21,23390066,130983404⟩ := move_good p1411 52

set_option maxRecDepth 30000 in
private theorem p1556 : Good weight ⟨52,21,6888298,130983404⟩ := join_good p1554 p1555

set_option maxRecDepth 30000 in
private theorem p1557 : Good weight ⟨53,21,25147900,166024111⟩ := move_good p1413 53

set_option maxRecDepth 30000 in
private theorem p1558 : Good weight ⟨53,21,6888298,166024111⟩ := join_good p1556 p1557

set_option maxRecDepth 30000 in
private theorem p1559 : Good weight ⟨54,21,27030249,183807328⟩ := move_good p1415 54

set_option maxRecDepth 30000 in
private theorem p1560 : Good weight ⟨54,21,6888298,183807328⟩ := join_good p1558 p1559

set_option maxRecDepth 30000 in
private theorem p1561 : Good weight ⟨55,21,27686358,201203850⟩ := move_good p1417 55

set_option maxRecDepth 30000 in
private theorem p1562 : Good weight ⟨55,21,6888298,201203850⟩ := join_good p1560 p1561

set_option maxRecDepth 30000 in
private theorem p1563 : Good weight ⟨56,21,29743687,219301591⟩ := move_good p1419 56

set_option maxRecDepth 30000 in
private theorem p1564 : Good weight ⟨56,21,6888298,219301591⟩ := join_good p1562 p1563

set_option maxRecDepth 30000 in
private theorem p1565 : Good weight ⟨57,21,31191604,239879230⟩ := move_good p1421 57

set_option maxRecDepth 30000 in
private theorem p1566 : Good weight ⟨57,21,6888298,239879230⟩ := join_good p1564 p1565

set_option maxRecDepth 30000 in
private theorem p1567 : Good weight ⟨58,21,31939139,259957492⟩ := move_good p1423 58

set_option maxRecDepth 30000 in
private theorem p1568 : Good weight ⟨58,21,6888298,259957492⟩ := join_good p1566 p1567

set_option maxRecDepth 30000 in
private theorem p1569 : Good weight ⟨59,21,35921651,282613698⟩ := move_good p1425 59

set_option maxRecDepth 30000 in
private theorem p1570 : Good weight ⟨59,21,6888298,282613698⟩ := join_good p1568 p1569

set_option maxRecDepth 30000 in
private theorem p1571 : Good weight ⟨60,21,42225081,312148825⟩ := move_good p1427 60

set_option maxRecDepth 30000 in
private theorem p1572 : Good weight ⟨60,21,6888298,312148825⟩ := join_good p1570 p1571

set_option maxRecDepth 30000 in
private theorem p1573 : Good weight ⟨61,21,44192072,342187618⟩ := move_good p1429 61

set_option maxRecDepth 30000 in
private theorem p1574 : Good weight ⟨61,21,6888298,342187618⟩ := join_good p1572 p1573

set_option maxRecDepth 30000 in
private theorem p1575 : Good weight ⟨62,21,45204460,370334168⟩ := move_good p1431 62

set_option maxRecDepth 30000 in
private theorem p1576 : Good weight ⟨62,21,6888298,370334168⟩ := join_good p1574 p1575

set_option maxRecDepth 30000 in
private theorem p1577 : Good weight ⟨63,21,47288269,403344979⟩ := move_good p1433 63

set_option maxRecDepth 30000 in
private theorem p1578 : Good weight ⟨63,21,6888298,403344979⟩ := join_good p1576 p1577

set_option maxRecDepth 30000 in
private theorem p1579 : Good weight ⟨64,21,55228159,440162484⟩ := move_good p1435 64

set_option maxRecDepth 30000 in
private theorem p1580 : Good weight ⟨64,21,6888298,440162484⟩ := join_good p1578 p1579

set_option maxRecDepth 30000 in
private theorem p1581 : Good weight ⟨65,21,58954430,481173562⟩ := move_good p1437 65

set_option maxRecDepth 30000 in
private theorem p1582 : Good weight ⟨65,21,6888298,481173562⟩ := join_good p1580 p1581

set_option maxRecDepth 30000 in
private theorem p1583 : Good weight ⟨66,21,65622803,525928259⟩ := move_good p1439 66

set_option maxRecDepth 30000 in
private theorem p1584 : Good weight ⟨66,21,6888298,525928259⟩ := join_good p1582 p1583

set_option maxRecDepth 30000 in
private theorem p1585 : Good weight ⟨67,21,67027621,573473519⟩ := move_good p1441 67

set_option maxRecDepth 30000 in
private theorem p1586 : Good weight ⟨67,21,6888298,573473519⟩ := join_good p1584 p1585

set_option maxRecDepth 30000 in
private theorem p1587 : Good weight ⟨68,21,69910618,621967216⟩ := move_good p1443 68

set_option maxRecDepth 30000 in
private theorem p1588 : Good weight ⟨68,21,6888298,621967216⟩ := join_good p1586 p1587

set_option maxRecDepth 30000 in
private theorem p1589 : Good weight ⟨69,21,74422740,671902726⟩ := move_good p1445 69

set_option maxRecDepth 30000 in
private theorem p1590 : Good weight ⟨69,21,6888298,671902726⟩ := join_good p1588 p1589

set_option maxRecDepth 30000 in
private theorem p1591 : Good weight ⟨70,21,80801134,728409564⟩ := move_good p1447 70

set_option maxRecDepth 30000 in
private theorem p1592 : Good weight ⟨70,21,6888298,728409564⟩ := join_good p1590 p1591

set_option maxRecDepth 30000 in
private theorem p1593 : Good weight ⟨71,21,85866767,784431868⟩ := move_good p1449 71

set_option maxRecDepth 30000 in
private theorem p1594 : Good weight ⟨71,21,6888298,784431868⟩ := join_good p1592 p1593

set_option maxRecDepth 30000 in
private theorem p1595 : Good weight ⟨72,21,91182843,847105917⟩ := move_good p1451 72

set_option maxRecDepth 30000 in
private theorem p1596 : Good weight ⟨72,21,6888298,847105917⟩ := join_good p1594 p1595

set_option maxRecDepth 30000 in
private theorem p1597 : Good weight ⟨73,21,94870034,911756089⟩ := move_good p1453 73

set_option maxRecDepth 30000 in
private theorem p1598 : Good weight ⟨73,21,6888298,911756089⟩ := join_good p1596 p1597

set_option maxRecDepth 30000 in
private theorem p1599 : Good weight ⟨74,21,100621627,972557035⟩ := move_good p1455 74

set_option maxRecDepth 30000 in
private theorem p1600 : Good weight ⟨74,21,6888298,972557035⟩ := join_good p1598 p1599

set_option maxRecDepth 30000 in
private theorem p1601 : Good weight ⟨75,21,108715593,1046136177⟩ := move_good p1457 75

set_option maxRecDepth 30000 in
private theorem p1602 : Good weight ⟨75,21,6888298,1046136177⟩ := join_good p1600 p1601

set_option maxRecDepth 30000 in
private theorem p1603 : Good weight ⟨76,21,112950446,1115048258⟩ := move_good p1459 76

set_option maxRecDepth 30000 in
private theorem p1604 : Good weight ⟨76,21,6888298,1115048258⟩ := join_good p1602 p1603

set_option maxRecDepth 30000 in
private theorem p1605 : Good weight ⟨77,21,121808660,1191009964⟩ := move_good p1461 77

set_option maxRecDepth 30000 in
private theorem p1606 : Good weight ⟨77,21,6888298,1191009964⟩ := join_good p1604 p1605

set_option maxRecDepth 30000 in
private theorem p1607 : Good weight ⟨78,21,133636709,1276518451⟩ := move_good p1463 78

set_option maxRecDepth 30000 in
private theorem p1608 : Good weight ⟨78,21,6888298,1276518451⟩ := join_good p1606 p1607

set_option maxRecDepth 30000 in
private theorem p1609 : Good weight ⟨79,21,136106323,1363476631⟩ := move_good p1465 79

set_option maxRecDepth 30000 in
private theorem p1610 : Good weight ⟨79,21,6888298,1363476631⟩ := join_good p1608 p1609

set_option maxRecDepth 30000 in
private theorem p1611 : Good weight ⟨80,21,148992894,1447418498⟩ := move_good p1467 80

set_option maxRecDepth 30000 in
private theorem p1612 : Good weight ⟨80,21,6888298,1447418498⟩ := join_good p1610 p1611

set_option maxRecDepth 30000 in
private theorem p1613 : Good weight ⟨31,21,6870407,6887188⟩ := move_good p1342 31

set_option maxRecDepth 30000 in
private theorem p1614 : Good weight ⟨32,22,8924092,8940873⟩ := move_good p1613 32

set_option maxRecDepth 30000 in
private theorem p1615 : Good weight ⟨30,20,4706340,4718975⟩ := by
  have eq : flip weight ⟨30,10,3278856,3291491⟩ = ⟨30,20,4706340,4718975⟩ := by decide +kernel
  exact eq ▸ flip_good p126

set_option maxRecDepth 30000 in
private theorem p1616 : Good weight ⟨32,21,6760025,6772660⟩ := move_good p1615 32

set_option maxRecDepth 30000 in
private theorem p1617 : Good weight ⟨31,21,6768527,6781654⟩ := move_good p1324 31

set_option maxRecDepth 30000 in
private theorem p1618 : Good weight ⟨30,20,4726889,4735135⟩ := by
  have eq : flip weight ⟨30,10,3262696,3270942⟩ = ⟨30,20,4726889,4735135⟩ := by decide +kernel
  exact eq ▸ flip_good p123

set_option maxRecDepth 30000 in
private theorem p1619 : Good weight ⟨32,21,6780574,6788820⟩ := move_good p1618 32

set_option maxRecDepth 30000 in
private theorem p1620 : Good weight ⟨32,21,6760025,6781654⟩ := join_good p1616 p1617

set_option maxRecDepth 30000 in
private theorem p1621 : Good weight ⟨32,21,6760025,6788820⟩ := join_good p1620 p1619

set_option maxRecDepth 30000 in
private theorem p1622 : Good weight ⟨33,22,8926215,8955010⟩ := move_good p1621 33

set_option maxRecDepth 30000 in
private theorem p1623 : Good weight ⟨32,22,8941983,8971905⟩ := move_good p1472 32

set_option maxRecDepth 30000 in
private theorem p1624 : Good weight ⟨31,21,6789444,6824816⟩ := move_good p1330 31

set_option maxRecDepth 30000 in
private theorem p1625 : Good weight ⟨30,20,4770388,4777928⟩ := by
  have eq : flip weight ⟨30,10,3219903,3227443⟩ = ⟨30,20,4770388,4777928⟩ := by decide +kernel
  exact eq ▸ flip_good p118

set_option maxRecDepth 30000 in
private theorem p1626 : Good weight ⟨32,21,6824073,6831613⟩ := move_good p1625 32

set_option maxRecDepth 30000 in
private theorem p1627 : Good weight ⟨32,21,6789444,6831613⟩ := join_good p1624 p1626

set_option maxRecDepth 30000 in
private theorem p1628 : Good weight ⟨33,22,8955634,8997803⟩ := move_good p1627 33

set_option maxRecDepth 30000 in
private theorem p1629 : Good weight ⟨32,22,8971907,9121821⟩ := move_good p1475 32

set_option maxRecDepth 30000 in
private theorem p1630 : Good weight ⟨33,22,9054488,11976153⟩ := move_good p1516 33

set_option maxRecDepth 30000 in
private theorem p1631 : Good weight ⟨33,22,8924092,8955010⟩ := join_good p1614 p1622

set_option maxRecDepth 30000 in
private theorem p1632 : Good weight ⟨33,22,8924092,8971905⟩ := join_good p1631 p1623

set_option maxRecDepth 30000 in
private theorem p1633 : Good weight ⟨33,22,8924092,8997803⟩ := join_good p1632 p1628

set_option maxRecDepth 30000 in
private theorem p1634 : Good weight ⟨33,22,8924092,9121821⟩ := join_good p1633 p1629

set_option maxRecDepth 30000 in
private theorem p1635 : Good weight ⟨33,22,8924092,11976153⟩ := join_good p1634 p1630

set_option maxRecDepth 30000 in
private theorem p1636 : Good weight ⟨34,22,9419853,14640108⟩ := move_good p1518 34

set_option maxRecDepth 30000 in
private theorem p1637 : Good weight ⟨34,22,8924092,14640108⟩ := join_good p1635 p1636

set_option maxRecDepth 30000 in
private theorem p1638 : Good weight ⟨35,22,9829597,17620511⟩ := move_good p1520 35

set_option maxRecDepth 30000 in
private theorem p1639 : Good weight ⟨35,22,8924092,17620511⟩ := join_good p1637 p1638

set_option maxRecDepth 30000 in
private theorem p1640 : Good weight ⟨36,22,10129116,20748878⟩ := move_good p1522 36

set_option maxRecDepth 30000 in
private theorem p1641 : Good weight ⟨36,22,8924092,20748878⟩ := join_good p1639 p1640

set_option maxRecDepth 30000 in
private theorem p1642 : Good weight ⟨37,22,10620569,24198632⟩ := move_good p1524 37

set_option maxRecDepth 30000 in
private theorem p1643 : Good weight ⟨37,22,8924092,24198632⟩ := join_good p1641 p1642

set_option maxRecDepth 30000 in
private theorem p1644 : Good weight ⟨38,22,11165905,28238560⟩ := move_good p1526 38

set_option maxRecDepth 30000 in
private theorem p1645 : Good weight ⟨38,22,8924092,28238560⟩ := join_good p1643 p1644

set_option maxRecDepth 30000 in
private theorem p1646 : Good weight ⟨39,22,11360311,32160304⟩ := move_good p1528 39

set_option maxRecDepth 30000 in
private theorem p1647 : Good weight ⟨39,22,8924092,32160304⟩ := join_good p1645 p1646

set_option maxRecDepth 30000 in
private theorem p1648 : Good weight ⟨40,22,12433562,37165006⟩ := move_good p1530 40

set_option maxRecDepth 30000 in
private theorem p1649 : Good weight ⟨40,22,8924092,37165006⟩ := join_good p1647 p1648

set_option maxRecDepth 30000 in
private theorem p1650 : Good weight ⟨41,22,12669498,42151572⟩ := move_good p1532 41

set_option maxRecDepth 30000 in
private theorem p1651 : Good weight ⟨41,22,8924092,42151572⟩ := join_good p1649 p1650

set_option maxRecDepth 30000 in
private theorem p1652 : Good weight ⟨42,22,13163875,47357625⟩ := move_good p1534 42

set_option maxRecDepth 30000 in
private theorem p1653 : Good weight ⟨42,22,8924092,47357625⟩ := join_good p1651 p1652

set_option maxRecDepth 30000 in
private theorem p1654 : Good weight ⟨43,22,13422628,52216763⟩ := move_good p1536 43

set_option maxRecDepth 30000 in
private theorem p1655 : Good weight ⟨43,22,8924092,52216763⟩ := join_good p1653 p1654

set_option maxRecDepth 30000 in
private theorem p1656 : Good weight ⟨44,22,15147129,58439800⟩ := move_good p1538 44

set_option maxRecDepth 30000 in
private theorem p1657 : Good weight ⟨44,22,8924092,58439800⟩ := join_good p1655 p1656

set_option maxRecDepth 30000 in
private theorem p1658 : Good weight ⟨45,22,17192354,66679546⟩ := move_good p1540 45

set_option maxRecDepth 30000 in
private theorem p1659 : Good weight ⟨45,22,8924092,66679546⟩ := join_good p1657 p1658

set_option maxRecDepth 30000 in
private theorem p1660 : Good weight ⟨46,22,17951789,75190565⟩ := move_good p1542 46

set_option maxRecDepth 30000 in
private theorem p1661 : Good weight ⟨46,22,8924092,75190565⟩ := join_good p1659 p1660

set_option maxRecDepth 30000 in
private theorem p1662 : Good weight ⟨47,22,18346875,83579065⟩ := move_good p1544 47

set_option maxRecDepth 30000 in
private theorem p1663 : Good weight ⟨47,22,8924092,83579065⟩ := join_good p1661 p1662

set_option maxRecDepth 30000 in
private theorem p1664 : Good weight ⟨48,22,19168696,92648569⟩ := move_good p1546 48

set_option maxRecDepth 30000 in
private theorem p1665 : Good weight ⟨48,22,8924092,92648569⟩ := join_good p1663 p1664

set_option maxRecDepth 30000 in
private theorem p1666 : Good weight ⟨49,22,20483334,102065751⟩ := move_good p1548 49

set_option maxRecDepth 30000 in
private theorem p1667 : Good weight ⟨49,22,8924092,102065751⟩ := join_good p1665 p1666

set_option maxRecDepth 30000 in
private theorem p1668 : Good weight ⟨50,22,20944142,112388425⟩ := move_good p1550 50

set_option maxRecDepth 30000 in
private theorem p1669 : Good weight ⟨50,22,8924092,112388425⟩ := join_good p1667 p1668

set_option maxRecDepth 30000 in
private theorem p1670 : Good weight ⟨51,22,23426323,123567368⟩ := move_good p1552 51

set_option maxRecDepth 30000 in
private theorem p1671 : Good weight ⟨51,22,8924092,123567368⟩ := join_good p1669 p1670

set_option maxRecDepth 30000 in
private theorem p1672 : Good weight ⟨52,22,25065258,136807092⟩ := move_good p1554 52

set_option maxRecDepth 30000 in
private theorem p1673 : Good weight ⟨52,22,8924092,136807092⟩ := join_good p1671 p1672

set_option maxRecDepth 30000 in
private theorem p1674 : Good weight ⟨53,22,26823092,150918198⟩ := move_good p1556 53

set_option maxRecDepth 30000 in
private theorem p1675 : Good weight ⟨53,22,8924092,150918198⟩ := join_good p1673 p1674

set_option maxRecDepth 30000 in
private theorem p1676 : Good weight ⟨54,22,28705441,187841254⟩ := move_good p1558 54

set_option maxRecDepth 30000 in
private theorem p1677 : Good weight ⟨54,22,8924092,187841254⟩ := join_good p1675 p1676

set_option maxRecDepth 30000 in
private theorem p1678 : Good weight ⟨55,22,29361550,206280580⟩ := move_good p1560 55

set_option maxRecDepth 30000 in
private theorem p1679 : Good weight ⟨55,22,8924092,206280580⟩ := join_good p1677 p1678

set_option maxRecDepth 30000 in
private theorem p1680 : Good weight ⟨56,22,31418879,225734431⟩ := move_good p1562 56

set_option maxRecDepth 30000 in
private theorem p1681 : Good weight ⟨56,22,8924092,225734431⟩ := join_good p1679 p1680

set_option maxRecDepth 30000 in
private theorem p1682 : Good weight ⟨57,22,32866796,245280089⟩ := move_good p1564 57

set_option maxRecDepth 30000 in
private theorem p1683 : Good weight ⟨57,22,8924092,245280089⟩ := join_good p1681 p1682

set_option maxRecDepth 30000 in
private theorem p1684 : Good weight ⟨58,22,33614331,266605263⟩ := move_good p1566 58

set_option maxRecDepth 30000 in
private theorem p1685 : Good weight ⟨58,22,8924092,266605263⟩ := join_good p1683 p1684

set_option maxRecDepth 30000 in
private theorem p1686 : Good weight ⟨59,22,37596843,290666037⟩ := move_good p1568 59

set_option maxRecDepth 30000 in
private theorem p1687 : Good weight ⟨59,22,8924092,290666037⟩ := join_good p1685 p1686

set_option maxRecDepth 30000 in
private theorem p1688 : Good weight ⟨60,22,43900273,319625673⟩ := move_good p1570 60

set_option maxRecDepth 30000 in
private theorem p1689 : Good weight ⟨60,22,8924092,319625673⟩ := join_good p1687 p1688

set_option maxRecDepth 30000 in
private theorem p1690 : Good weight ⟨61,22,45867264,351127791⟩ := move_good p1572 61

set_option maxRecDepth 30000 in
private theorem p1691 : Good weight ⟨61,22,8924092,351127791⟩ := join_good p1689 p1690

set_option maxRecDepth 30000 in
private theorem p1692 : Good weight ⟨62,22,46879652,382178972⟩ := move_good p1574 62

set_option maxRecDepth 30000 in
private theorem p1693 : Good weight ⟨62,22,8924092,382178972⟩ := join_good p1691 p1692

set_option maxRecDepth 30000 in
private theorem p1694 : Good weight ⟨63,22,48963461,412409331⟩ := move_good p1576 63

set_option maxRecDepth 30000 in
private theorem p1695 : Good weight ⟨63,22,8924092,412409331⟩ := join_good p1693 p1694

set_option maxRecDepth 30000 in
private theorem p1696 : Good weight ⟨64,22,56903351,453360032⟩ := move_good p1578 64

set_option maxRecDepth 30000 in
private theorem p1697 : Good weight ⟨64,22,8924092,453360032⟩ := join_good p1695 p1696

set_option maxRecDepth 30000 in
private theorem p1698 : Good weight ⟨65,22,60629622,493903808⟩ := move_good p1580 65

set_option maxRecDepth 30000 in
private theorem p1699 : Good weight ⟨65,22,8924092,493903808⟩ := join_good p1697 p1698

set_option maxRecDepth 30000 in
private theorem p1700 : Good weight ⟨66,22,67297995,541583259⟩ := move_good p1582 66

set_option maxRecDepth 30000 in
private theorem p1701 : Good weight ⟨66,22,8924092,541583259⟩ := join_good p1699 p1700

set_option maxRecDepth 30000 in
private theorem p1702 : Good weight ⟨67,22,68702813,587742774⟩ := move_good p1584 67

set_option maxRecDepth 30000 in
private theorem p1703 : Good weight ⟨67,22,8924092,587742774⟩ := join_good p1701 p1702

set_option maxRecDepth 30000 in
private theorem p1704 : Good weight ⟨68,22,71585810,638171031⟩ := move_good p1586 68

set_option maxRecDepth 30000 in
private theorem p1705 : Good weight ⟨68,22,8924092,638171031⟩ := join_good p1703 p1704

set_option maxRecDepth 30000 in
private theorem p1706 : Good weight ⟨69,22,76097932,691176850⟩ := move_good p1588 69

set_option maxRecDepth 30000 in
private theorem p1707 : Good weight ⟨69,22,8924092,691176850⟩ := join_good p1705 p1706

set_option maxRecDepth 30000 in
private theorem p1708 : Good weight ⟨70,22,82476326,747490754⟩ := move_good p1590 70

set_option maxRecDepth 30000 in
private theorem p1709 : Good weight ⟨70,22,8924092,747490754⟩ := join_good p1707 p1708

set_option maxRecDepth 30000 in
private theorem p1710 : Good weight ⟨71,22,87541959,809063225⟩ := move_good p1592 71

set_option maxRecDepth 30000 in
private theorem p1711 : Good weight ⟨71,22,8924092,809063225⟩ := join_good p1709 p1710

set_option maxRecDepth 30000 in
private theorem p1712 : Good weight ⟨72,22,92858035,870401605⟩ := move_good p1594 72

set_option maxRecDepth 30000 in
private theorem p1713 : Good weight ⟨72,22,8924092,870401605⟩ := join_good p1711 p1712

set_option maxRecDepth 30000 in
private theorem p1714 : Good weight ⟨73,22,96545226,936762845⟩ := move_good p1596 73

set_option maxRecDepth 30000 in
private theorem p1715 : Good weight ⟨73,22,8924092,936762845⟩ := join_good p1713 p1714

set_option maxRecDepth 30000 in
private theorem p1716 : Good weight ⟨74,22,102296819,1007164610⟩ := move_good p1598 74

set_option maxRecDepth 30000 in
private theorem p1717 : Good weight ⟨74,22,8924092,1007164610⟩ := join_good p1715 p1716

set_option maxRecDepth 30000 in
private theorem p1718 : Good weight ⟨75,22,110390785,1076059522⟩ := move_good p1600 75

set_option maxRecDepth 30000 in
private theorem p1719 : Good weight ⟨75,22,8924092,1076059522⟩ := join_good p1717 p1718

set_option maxRecDepth 30000 in
private theorem p1720 : Good weight ⟨76,22,114625638,1153873517⟩ := move_good p1602 76

set_option maxRecDepth 30000 in
private theorem p1721 : Good weight ⟨76,22,8924092,1153873517⟩ := join_good p1719 p1720

set_option maxRecDepth 30000 in
private theorem p1722 : Good weight ⟨77,22,123483852,1231643812⟩ := move_good p1604 77

set_option maxRecDepth 30000 in
private theorem p1723 : Good weight ⟨77,22,8924092,1231643812⟩ := join_good p1721 p1722

set_option maxRecDepth 30000 in
private theorem p1724 : Good weight ⟨78,22,135311901,1319433567⟩ := move_good p1606 78

set_option maxRecDepth 30000 in
private theorem p1725 : Good weight ⟨78,22,8924092,1319433567⟩ := join_good p1723 p1724

set_option maxRecDepth 30000 in
private theorem p1726 : Good weight ⟨79,22,137781515,1407411668⟩ := move_good p1608 79

set_option maxRecDepth 30000 in
private theorem p1727 : Good weight ⟨79,22,8924092,1407411668⟩ := join_good p1725 p1726

set_option maxRecDepth 30000 in
private theorem p1728 : Good weight ⟨80,22,150668086,1507256419⟩ := move_good p1610 80

set_option maxRecDepth 30000 in
private theorem p1729 : Good weight ⟨80,22,8924092,1507256419⟩ := join_good p1727 p1728

set_option maxRecDepth 30000 in
private theorem p1730 : Good weight ⟨32,22,8822212,8835339⟩ := move_good p1617 32

set_option maxRecDepth 30000 in
private theorem p1731 : Good weight ⟨33,23,10988402,11001529⟩ := move_good p1730 33

set_option maxRecDepth 30000 in
private theorem p1732 : Good weight ⟨31,21,6408856,6431808⟩ := move_good p1473 31

set_option maxRecDepth 30000 in
private theorem p1733 : Good weight ⟨32,22,8462541,8485493⟩ := move_good p1732 32

set_option maxRecDepth 30000 in
private theorem p1734 : Good weight ⟨34,23,10994096,11017048⟩ := move_good p1733 34

set_option maxRecDepth 30000 in
private theorem p1735 : Good weight ⟨32,22,8843129,8878501⟩ := move_good p1624 32

set_option maxRecDepth 30000 in
private theorem p1736 : Good weight ⟨33,23,11009319,11044691⟩ := move_good p1735 33

set_option maxRecDepth 30000 in
private theorem p1737 : Good weight ⟨30,20,4894563,4919687⟩ := by
  have eq : flip weight ⟨30,10,3078144,3103268⟩ = ⟨30,20,4894563,4919687⟩ := by decide +kernel
  exact eq ▸ flip_good p166

set_option maxRecDepth 30000 in
private theorem p1738 : Good weight ⟨31,21,6449984,6475108⟩ := move_good p1737 31

set_option maxRecDepth 30000 in
private theorem p1739 : Good weight ⟨32,22,8503669,8528793⟩ := move_good p1738 32

set_option maxRecDepth 30000 in
private theorem p1740 : Good weight ⟨34,23,11035224,11060348⟩ := move_good p1739 34

set_option maxRecDepth 30000 in
private theorem p1741 : Good weight ⟨31,21,6832549,6851829⟩ := move_good p1336 31

set_option maxRecDepth 30000 in
private theorem p1742 : Good weight ⟨32,22,8886234,8905514⟩ := move_good p1741 32

set_option maxRecDepth 30000 in
private theorem p1743 : Good weight ⟨33,23,11052424,11071704⟩ := move_good p1742 33

set_option maxRecDepth 30000 in
private theorem p1744 : Good weight ⟨30,20,4919689,4943835⟩ := by
  have eq : flip weight ⟨30,10,3053996,3078142⟩ = ⟨30,20,4919689,4943835⟩ := by decide +kernel
  exact eq ▸ flip_good p181

set_option maxRecDepth 30000 in
private theorem p1745 : Good weight ⟨31,21,6475110,6499256⟩ := move_good p1744 31

set_option maxRecDepth 30000 in
private theorem p1746 : Good weight ⟨32,22,8528795,8552941⟩ := move_good p1745 32

set_option maxRecDepth 30000 in
private theorem p1747 : Good weight ⟨34,23,11060350,11084496⟩ := move_good p1746 34

set_option maxRecDepth 30000 in
private theorem p1748 : Good weight ⟨31,21,6851831,6870405⟩ := move_good p1339 31

set_option maxRecDepth 30000 in
private theorem p1749 : Good weight ⟨32,22,8905516,8924090⟩ := move_good p1748 32

set_option maxRecDepth 30000 in
private theorem p1750 : Good weight ⟨33,23,11071706,11090280⟩ := move_good p1749 33

set_option maxRecDepth 30000 in
private theorem p1751 : Good weight ⟨30,20,4944162,4967535⟩ := by
  have eq : flip weight ⟨30,10,3030296,3053669⟩ = ⟨30,20,4944162,4967535⟩ := by decide +kernel
  exact eq ▸ flip_good p156

set_option maxRecDepth 30000 in
private theorem p1752 : Good weight ⟨31,21,6499583,6522956⟩ := move_good p1751 31

set_option maxRecDepth 30000 in
private theorem p1753 : Good weight ⟨32,22,8553268,8576641⟩ := move_good p1752 32

set_option maxRecDepth 30000 in
private theorem p1754 : Good weight ⟨33,22,8575046,8597998⟩ := move_good p1732 33

set_option maxRecDepth 30000 in
private theorem p1755 : Good weight ⟨30,20,4979705,4999189⟩ := by
  have eq : flip weight ⟨30,10,2998642,3018126⟩ = ⟨30,20,4979705,4999189⟩ := by decide +kernel
  exact eq ▸ flip_good p171

set_option maxRecDepth 30000 in
private theorem p1756 : Good weight ⟨31,21,6535126,6554610⟩ := move_good p1755 31

set_option maxRecDepth 30000 in
private theorem p1757 : Good weight ⟨32,22,8588811,8608295⟩ := move_good p1756 32

set_option maxRecDepth 30000 in
private theorem p1758 : Good weight ⟨30,20,4876389,4894561⟩ := by
  have eq : flip weight ⟨30,10,3103270,3121442⟩ = ⟨30,20,4876389,4894561⟩ := by decide +kernel
  exact eq ▸ flip_good p169

set_option maxRecDepth 30000 in
private theorem p1759 : Good weight ⟨31,21,6431810,6449982⟩ := move_good p1758 31

set_option maxRecDepth 30000 in
private theorem p1760 : Good weight ⟨33,22,8598000,8616172⟩ := move_good p1759 33

set_option maxRecDepth 30000 in
private theorem p1761 : Good weight ⟨31,21,6554612,6587526⟩ := move_good p1476 31

set_option maxRecDepth 30000 in
private theorem p1762 : Good weight ⟨32,22,8608297,8641211⟩ := move_good p1761 32

set_option maxRecDepth 30000 in
private theorem p1763 : Good weight ⟨33,22,8616174,8641298⟩ := move_good p1738 33

set_option maxRecDepth 30000 in
private theorem p1764 : Good weight ⟨33,22,8553268,8597998⟩ := join_good p1753 p1754

set_option maxRecDepth 30000 in
private theorem p1765 : Good weight ⟨33,22,8553268,8608295⟩ := join_good p1764 p1757

set_option maxRecDepth 30000 in
private theorem p1766 : Good weight ⟨33,22,8553268,8616172⟩ := join_good p1765 p1760

set_option maxRecDepth 30000 in
private theorem p1767 : Good weight ⟨33,22,8553268,8641211⟩ := join_good p1766 p1762

set_option maxRecDepth 30000 in
private theorem p1768 : Good weight ⟨33,22,8553268,8641298⟩ := join_good p1767 p1763

set_option maxRecDepth 30000 in
private theorem p1769 : Good weight ⟨34,23,11084823,11172853⟩ := move_good p1768 34

set_option maxRecDepth 30000 in
private theorem p1770 : Good weight ⟨33,23,11138097,11288011⟩ := move_good p1629 33

set_option maxRecDepth 30000 in
private theorem p1771 : Good weight ⟨30,10,3548241,3552114⟩ := FourthSuffixBank.Cert.stage30 (10,3548241,3552114) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p1772 : Good weight ⟨30,20,4445717,4449590⟩ := by
  have eq : flip weight ⟨30,10,3548241,3552114⟩ = ⟨30,20,4445717,4449590⟩ := by decide +kernel
  exact eq ▸ flip_good p1771

set_option maxRecDepth 30000 in
private theorem p1773 : Good weight ⟨32,21,6499402,6503275⟩ := move_good p1772 32

set_option maxRecDepth 30000 in
private theorem p1774 : Good weight ⟨32,21,6499402,6522956⟩ := join_good p1773 p1752

set_option maxRecDepth 30000 in
private theorem p1775 : Good weight ⟨33,22,8665592,8689146⟩ := move_good p1774 33

set_option maxRecDepth 30000 in
private theorem p1776 : Good weight ⟨31,21,6619479,6639591⟩ := move_good p1489 31

set_option maxRecDepth 30000 in
private theorem p1777 : Good weight ⟨32,22,8673164,8693276⟩ := move_good p1776 32

set_option maxRecDepth 30000 in
private theorem p1778 : Good weight ⟨30,20,4967537,4979703⟩ := by
  have eq : flip weight ⟨30,10,3018128,3030294⟩ = ⟨30,20,4967537,4979703⟩ := by decide +kernel
  exact eq ▸ flip_good p153

set_option maxRecDepth 30000 in
private theorem p1779 : Good weight ⟨31,21,6522958,6535124⟩ := move_good p1778 31

set_option maxRecDepth 30000 in
private theorem p1780 : Good weight ⟨33,22,8689148,8701314⟩ := move_good p1779 33

set_option maxRecDepth 30000 in
private theorem p1781 : Good weight ⟨31,21,6639593,6676015⟩ := move_good p1492 31

set_option maxRecDepth 30000 in
private theorem p1782 : Good weight ⟨32,22,8693278,8729700⟩ := move_good p1781 32

set_option maxRecDepth 30000 in
private theorem p1783 : Good weight ⟨33,22,8720802,8753716⟩ := move_good p1761 33

set_option maxRecDepth 30000 in
private theorem p1784 : Good weight ⟨31,21,6677641,6757737⟩ := move_good p1502 31

set_option maxRecDepth 30000 in
private theorem p1785 : Good weight ⟨32,22,8731326,8811422⟩ := move_good p1784 32

set_option maxRecDepth 30000 in
private theorem p1786 : Good weight ⟨30,20,4617273,4627915⟩ := by
  have eq : flip weight ⟨30,10,3369916,3380558⟩ = ⟨30,20,4617273,4627915⟩ := by decide +kernel
  exact eq ▸ flip_good p145

set_option maxRecDepth 30000 in
private theorem p1787 : Good weight ⟨32,21,6670958,6681600⟩ := move_good p1786 32

set_option maxRecDepth 30000 in
private theorem p1788 : Good weight ⟨32,21,6639593,6681600⟩ := join_good p1781 p1787

set_option maxRecDepth 30000 in
private theorem p1789 : Good weight ⟨32,21,6639593,6757737⟩ := join_good p1788 p1784

set_option maxRecDepth 30000 in
private theorem p1790 : Good weight ⟨33,22,8805783,8923927⟩ := move_good p1789 33

set_option maxRecDepth 30000 in
private theorem p1791 : Good weight ⟨33,22,8665592,8693276⟩ := join_good p1775 p1777

set_option maxRecDepth 30000 in
private theorem p1792 : Good weight ⟨33,22,8665592,8701314⟩ := join_good p1791 p1780

set_option maxRecDepth 30000 in
private theorem p1793 : Good weight ⟨33,22,8665592,8729700⟩ := join_good p1792 p1782

set_option maxRecDepth 30000 in
private theorem p1794 : Good weight ⟨33,22,8665592,8753716⟩ := join_good p1793 p1783

set_option maxRecDepth 30000 in
private theorem p1795 : Good weight ⟨33,22,8665592,8811422⟩ := join_good p1794 p1785

set_option maxRecDepth 30000 in
private theorem p1796 : Good weight ⟨33,22,8665592,8923927⟩ := join_good p1795 p1790

set_option maxRecDepth 30000 in
private theorem p1797 : Good weight ⟨33,22,8665592,8924090⟩ := join_good p1796 p1749

set_option maxRecDepth 30000 in
private theorem p1798 : Good weight ⟨34,23,11197147,11455645⟩ := move_good p1797 34

set_option maxRecDepth 30000 in
private theorem p1799 : Good weight ⟨32,22,9273685,9337721⟩ := move_good p1504 32

set_option maxRecDepth 30000 in
private theorem p1800 : Good weight ⟨33,23,11439875,11503911⟩ := move_good p1799 33

set_option maxRecDepth 30000 in
private theorem p1801 : Good weight ⟨34,23,11455647,14507708⟩ := move_good p1635 34

set_option maxRecDepth 30000 in
private theorem p1802 : Good weight ⟨34,23,10988402,11017048⟩ := join_good p1731 p1734

set_option maxRecDepth 30000 in
private theorem p1803 : Good weight ⟨34,23,10988402,11044691⟩ := join_good p1802 p1736

set_option maxRecDepth 30000 in
private theorem p1804 : Good weight ⟨34,23,10988402,11060348⟩ := join_good p1803 p1740

set_option maxRecDepth 30000 in
private theorem p1805 : Good weight ⟨34,23,10988402,11071704⟩ := join_good p1804 p1743

set_option maxRecDepth 30000 in
private theorem p1806 : Good weight ⟨34,23,10988402,11084496⟩ := join_good p1805 p1747

set_option maxRecDepth 30000 in
private theorem p1807 : Good weight ⟨34,23,10988402,11090280⟩ := join_good p1806 p1750

set_option maxRecDepth 30000 in
private theorem p1808 : Good weight ⟨34,23,10988402,11172853⟩ := join_good p1807 p1769

set_option maxRecDepth 30000 in
private theorem p1809 : Good weight ⟨34,23,10988402,11288011⟩ := join_good p1808 p1770

set_option maxRecDepth 30000 in
private theorem p1810 : Good weight ⟨34,23,10988402,11455645⟩ := join_good p1809 p1798

set_option maxRecDepth 30000 in
private theorem p1811 : Good weight ⟨34,23,10988402,11503911⟩ := join_good p1810 p1800

set_option maxRecDepth 30000 in
private theorem p1812 : Good weight ⟨34,23,10988402,14507708⟩ := join_good p1811 p1801

set_option maxRecDepth 30000 in
private theorem p1813 : Good weight ⟨35,23,11865391,17581407⟩ := move_good p1637 35

set_option maxRecDepth 30000 in
private theorem p1814 : Good weight ⟨35,23,10988402,17581407⟩ := join_good p1812 p1813

set_option maxRecDepth 30000 in
private theorem p1815 : Good weight ⟨36,23,12164910,20861329⟩ := move_good p1639 36

set_option maxRecDepth 30000 in
private theorem p1816 : Good weight ⟨36,23,10988402,20861329⟩ := join_good p1814 p1815

set_option maxRecDepth 30000 in
private theorem p1817 : Good weight ⟨37,23,12656363,24481149⟩ := move_good p1641 37

set_option maxRecDepth 30000 in
private theorem p1818 : Good weight ⟨37,23,10988402,24481149⟩ := join_good p1816 p1817

set_option maxRecDepth 30000 in
private theorem p1819 : Good weight ⟨38,23,13201699,28476239⟩ := move_good p1643 38

set_option maxRecDepth 30000 in
private theorem p1820 : Good weight ⟨38,23,10988402,28476239⟩ := join_good p1818 p1819

set_option maxRecDepth 30000 in
private theorem p1821 : Good weight ⟨39,23,13396105,32710573⟩ := move_good p1645 39

set_option maxRecDepth 30000 in
private theorem p1822 : Good weight ⟨39,23,10988402,32710573⟩ := join_good p1820 p1821

set_option maxRecDepth 30000 in
private theorem p1823 : Good weight ⟨40,23,14469356,37705568⟩ := move_good p1647 40

set_option maxRecDepth 30000 in
private theorem p1824 : Good weight ⟨40,23,10988402,37705568⟩ := join_good p1822 p1823

set_option maxRecDepth 30000 in
private theorem p1825 : Good weight ⟨41,23,14705292,42946206⟩ := move_good p1649 41

set_option maxRecDepth 30000 in
private theorem p1826 : Good weight ⟨41,23,10988402,42946206⟩ := join_good p1824 p1825

set_option maxRecDepth 30000 in
private theorem p1827 : Good weight ⟨42,23,15199669,48427149⟩ := move_good p1651 42

set_option maxRecDepth 30000 in
private theorem p1828 : Good weight ⟨42,23,10988402,48427149⟩ := join_good p1826 p1827

set_option maxRecDepth 30000 in
private theorem p1829 : Good weight ⟨43,23,15458422,53891955⟩ := move_good p1653 43

set_option maxRecDepth 30000 in
private theorem p1830 : Good weight ⟨43,23,10988402,53891955⟩ := join_good p1828 p1829

set_option maxRecDepth 30000 in
private theorem p1831 : Good weight ⟨44,23,17182923,60475594⟩ := move_good p1655 44

set_option maxRecDepth 30000 in
private theorem p1832 : Good weight ⟨44,23,10988402,60475594⟩ := join_good p1830 p1831

set_option maxRecDepth 30000 in
private theorem p1833 : Good weight ⟨45,23,19228148,68743856⟩ := move_good p1657 45

set_option maxRecDepth 30000 in
private theorem p1834 : Good weight ⟨45,23,10988402,68743856⟩ := join_good p1832 p1833

set_option maxRecDepth 30000 in
private theorem p1835 : Good weight ⟨46,23,19987583,77743037⟩ := move_good p1659 46

set_option maxRecDepth 30000 in
private theorem p1836 : Good weight ⟨46,23,10988402,77743037⟩ := join_good p1834 p1835

set_option maxRecDepth 30000 in
private theorem p1837 : Good weight ⟨47,23,20382669,86649142⟩ := move_good p1661 47

set_option maxRecDepth 30000 in
private theorem p1838 : Good weight ⟨47,23,10988402,86649142⟩ := join_good p1836 p1837

set_option maxRecDepth 30000 in
private theorem p1839 : Good weight ⟨48,23,21204490,95859463⟩ := move_good p1663 48

set_option maxRecDepth 30000 in
private theorem p1840 : Good weight ⟨48,23,10988402,95859463⟩ := join_good p1838 p1839

set_option maxRecDepth 30000 in
private theorem p1841 : Good weight ⟨49,23,22519128,106243605⟩ := move_good p1665 49

set_option maxRecDepth 30000 in
private theorem p1842 : Good weight ⟨49,23,10988402,106243605⟩ := join_good p1840 p1841

set_option maxRecDepth 30000 in
private theorem p1843 : Good weight ⟨50,23,22979936,116121595⟩ := move_good p1667 50

set_option maxRecDepth 30000 in
private theorem p1844 : Good weight ⟨50,23,10988402,116121595⟩ := join_good p1842 p1843

set_option maxRecDepth 30000 in
private theorem p1845 : Good weight ⟨51,23,25462117,128926450⟩ := move_good p1669 51

set_option maxRecDepth 30000 in
private theorem p1846 : Good weight ⟨51,23,10988402,128926450⟩ := join_good p1844 p1845

set_option maxRecDepth 30000 in
private theorem p1847 : Good weight ⟨52,23,27101052,141744328⟩ := move_good p1671 52

set_option maxRecDepth 30000 in
private theorem p1848 : Good weight ⟨52,23,10988402,141744328⟩ := join_good p1846 p1847

set_option maxRecDepth 30000 in
private theorem p1849 : Good weight ⟨53,23,28858886,156741886⟩ := move_good p1673 53

set_option maxRecDepth 30000 in
private theorem p1850 : Good weight ⟨53,23,10988402,156741886⟩ := join_good p1848 p1849

set_option maxRecDepth 30000 in
private theorem p1851 : Good weight ⟨54,23,30741235,172735341⟩ := move_good p1675 54

set_option maxRecDepth 30000 in
private theorem p1852 : Good weight ⟨54,23,10988402,172735341⟩ := join_good p1850 p1851

set_option maxRecDepth 30000 in
private theorem p1853 : Good weight ⟨55,23,31397344,210314506⟩ := move_good p1677 55

set_option maxRecDepth 30000 in
private theorem p1854 : Good weight ⟨55,23,10988402,210314506⟩ := join_good p1852 p1853

set_option maxRecDepth 30000 in
private theorem p1855 : Good weight ⟨56,23,33454673,230811161⟩ := move_good p1679 56

set_option maxRecDepth 30000 in
private theorem p1856 : Good weight ⟨56,23,10988402,230811161⟩ := join_good p1854 p1855

set_option maxRecDepth 30000 in
private theorem p1857 : Good weight ⟨57,23,34902590,251712929⟩ := move_good p1681 57

set_option maxRecDepth 30000 in
private theorem p1858 : Good weight ⟨57,23,10988402,251712929⟩ := join_good p1856 p1857

set_option maxRecDepth 30000 in
private theorem p1859 : Good weight ⟨58,23,35650125,272006122⟩ := move_good p1683 58

set_option maxRecDepth 30000 in
private theorem p1860 : Good weight ⟨58,23,10988402,272006122⟩ := join_good p1858 p1859

set_option maxRecDepth 30000 in
private theorem p1861 : Good weight ⟨59,23,39632637,297313808⟩ := move_good p1685 59

set_option maxRecDepth 30000 in
private theorem p1862 : Good weight ⟨59,23,10988402,297313808⟩ := join_good p1860 p1861

set_option maxRecDepth 30000 in
private theorem p1863 : Good weight ⟨60,23,45936067,327678012⟩ := move_good p1687 60

set_option maxRecDepth 30000 in
private theorem p1864 : Good weight ⟨60,23,10988402,327678012⟩ := join_good p1862 p1863

set_option maxRecDepth 30000 in
private theorem p1865 : Good weight ⟨61,23,47903058,358604639⟩ := move_good p1689 61

set_option maxRecDepth 30000 in
private theorem p1866 : Good weight ⟨61,23,10988402,358604639⟩ := join_good p1864 p1865

set_option maxRecDepth 30000 in
private theorem p1867 : Good weight ⟨62,23,48915446,391119145⟩ := move_good p1691 62

set_option maxRecDepth 30000 in
private theorem p1868 : Good weight ⟨62,23,10988402,391119145⟩ := join_good p1866 p1867

set_option maxRecDepth 30000 in
private theorem p1869 : Good weight ⟨63,23,50999255,424254135⟩ := move_good p1693 63

set_option maxRecDepth 30000 in
private theorem p1870 : Good weight ⟨63,23,10988402,424254135⟩ := join_good p1868 p1869

set_option maxRecDepth 30000 in
private theorem p1871 : Good weight ⟨64,23,58939145,462424384⟩ := move_good p1695 64

set_option maxRecDepth 30000 in
private theorem p1872 : Good weight ⟨64,23,10988402,462424384⟩ := join_good p1870 p1871

set_option maxRecDepth 30000 in
private theorem p1873 : Good weight ⟨65,23,62665416,507101356⟩ := move_good p1697 65

set_option maxRecDepth 30000 in
private theorem p1874 : Good weight ⟨65,23,10988402,507101356⟩ := join_good p1872 p1873

set_option maxRecDepth 30000 in
private theorem p1875 : Good weight ⟨66,23,69333789,554313505⟩ := move_good p1699 66

set_option maxRecDepth 30000 in
private theorem p1876 : Good weight ⟨66,23,10988402,554313505⟩ := join_good p1874 p1875

set_option maxRecDepth 30000 in
private theorem p1877 : Good weight ⟨67,23,70738607,603397774⟩ := move_good p1701 67

set_option maxRecDepth 30000 in
private theorem p1878 : Good weight ⟨67,23,10988402,603397774⟩ := join_good p1876 p1877

set_option maxRecDepth 30000 in
private theorem p1879 : Good weight ⟨68,23,73621604,652440286⟩ := move_good p1703 68

set_option maxRecDepth 30000 in
private theorem p1880 : Good weight ⟨68,23,10988402,652440286⟩ := join_good p1878 p1879

set_option maxRecDepth 30000 in
private theorem p1881 : Good weight ⟨69,23,78133726,707380665⟩ := move_good p1705 69

set_option maxRecDepth 30000 in
private theorem p1882 : Good weight ⟨69,23,10988402,707380665⟩ := join_good p1880 p1881

set_option maxRecDepth 30000 in
private theorem p1883 : Good weight ⟨70,23,84512120,766764878⟩ := move_good p1707 70

set_option maxRecDepth 30000 in
private theorem p1884 : Good weight ⟨70,23,10988402,766764878⟩ := join_good p1882 p1883

set_option maxRecDepth 30000 in
private theorem p1885 : Good weight ⟨71,23,89577753,828144415⟩ := move_good p1709 71

set_option maxRecDepth 30000 in
private theorem p1886 : Good weight ⟨71,23,10988402,828144415⟩ := join_good p1884 p1885

set_option maxRecDepth 30000 in
private theorem p1887 : Good weight ⟨72,23,94893829,895032962⟩ := move_good p1711 72

set_option maxRecDepth 30000 in
private theorem p1888 : Good weight ⟨72,23,10988402,895032962⟩ := join_good p1886 p1887

set_option maxRecDepth 30000 in
private theorem p1889 : Good weight ⟨73,23,98581020,960058533⟩ := move_good p1713 73

set_option maxRecDepth 30000 in
private theorem p1890 : Good weight ⟨73,23,10988402,960058533⟩ := join_good p1888 p1889

set_option maxRecDepth 30000 in
private theorem p1891 : Good weight ⟨74,23,104332613,1032171366⟩ := move_good p1715 74

set_option maxRecDepth 30000 in
private theorem p1892 : Good weight ⟨74,23,10988402,1032171366⟩ := join_good p1890 p1891

set_option maxRecDepth 30000 in
private theorem p1893 : Good weight ⟨75,23,112426579,1110667097⟩ := move_good p1717 75

set_option maxRecDepth 30000 in
private theorem p1894 : Good weight ⟨75,23,10988402,1110667097⟩ := join_good p1892 p1893

set_option maxRecDepth 30000 in
private theorem p1895 : Good weight ⟨76,23,116661432,1183796862⟩ := move_good p1719 76

set_option maxRecDepth 30000 in
private theorem p1896 : Good weight ⟨76,23,10988402,1183796862⟩ := join_good p1894 p1895

set_option maxRecDepth 30000 in
private theorem p1897 : Good weight ⟨77,23,125519646,1270469071⟩ := move_good p1721 77

set_option maxRecDepth 30000 in
private theorem p1898 : Good weight ⟨77,23,10988402,1270469071⟩ := join_good p1896 p1897

set_option maxRecDepth 30000 in
private theorem p1899 : Good weight ⟨78,23,137347695,1360067415⟩ := move_good p1723 78

set_option maxRecDepth 30000 in
private theorem p1900 : Good weight ⟨78,23,10988402,1360067415⟩ := join_good p1898 p1899

set_option maxRecDepth 30000 in
private theorem p1901 : Good weight ⟨79,23,139817309,1450326784⟩ := move_good p1725 79

set_option maxRecDepth 30000 in
private theorem p1902 : Good weight ⟨79,23,10988402,1450326784⟩ := join_good p1900 p1901

set_option maxRecDepth 30000 in
private theorem p1903 : Good weight ⟨34,24,13540874,13576246⟩ := move_good p1736 34

set_option maxRecDepth 30000 in
private theorem p1904 : Good weight ⟨33,23,10628731,10651683⟩ := move_good p1733 33

set_option maxRecDepth 30000 in
private theorem p1905 : Good weight ⟨35,24,13570030,13592982⟩ := move_good p1904 35

set_option maxRecDepth 30000 in
private theorem p1906 : Good weight ⟨34,24,13583979,13603259⟩ := move_good p1743 34

set_option maxRecDepth 30000 in
private theorem p1907 : Good weight ⟨32,22,8485495,8503667⟩ := move_good p1759 32

set_option maxRecDepth 30000 in
private theorem p1908 : Good weight ⟨33,23,10651685,10669857⟩ := move_good p1907 33

set_option maxRecDepth 30000 in
private theorem p1909 : Good weight ⟨35,24,13592984,13611156⟩ := move_good p1908 35

set_option maxRecDepth 30000 in
private theorem p1910 : Good weight ⟨34,24,13603261,13621835⟩ := move_good p1750 34

set_option maxRecDepth 30000 in
private theorem p1911 : Good weight ⟨33,23,10669859,10694983⟩ := move_good p1739 33

set_option maxRecDepth 30000 in
private theorem p1912 : Good weight ⟨35,24,13611158,13636282⟩ := move_good p1911 35

set_option maxRecDepth 30000 in
private theorem p1913 : Good weight ⟨33,23,11090282,11107063⟩ := move_good p1614 33

set_option maxRecDepth 30000 in
private theorem p1914 : Good weight ⟨34,24,13621837,13638618⟩ := move_good p1913 34

set_option maxRecDepth 30000 in
private theorem p1915 : Good weight ⟨33,23,10694985,10719131⟩ := move_good p1746 33

set_option maxRecDepth 30000 in
private theorem p1916 : Good weight ⟨35,24,13636284,13660430⟩ := move_good p1915 35

set_option maxRecDepth 30000 in
private theorem p1917 : Good weight ⟨33,23,11108173,11138095⟩ := move_good p1623 33

set_option maxRecDepth 30000 in
private theorem p1918 : Good weight ⟨34,24,13639728,13669650⟩ := move_good p1917 34

set_option maxRecDepth 30000 in
private theorem p1919 : Good weight ⟨33,23,10719458,10742831⟩ := move_good p1753 33

set_option maxRecDepth 30000 in
private theorem p1920 : Good weight ⟨35,24,13660757,13684130⟩ := move_good p1919 35

set_option maxRecDepth 30000 in
private theorem p1921 : Good weight ⟨34,24,13669652,13819566⟩ := move_good p1770 34

set_option maxRecDepth 30000 in
private theorem p1922 : Good weight ⟨33,23,10839354,10859466⟩ := move_good p1777 33

set_option maxRecDepth 30000 in
private theorem p1923 : Good weight ⟨31,21,6261761,6274396⟩ := move_good p1615 31

set_option maxRecDepth 30000 in
private theorem p1924 : Good weight ⟨32,22,8315446,8328081⟩ := move_good p1923 32

set_option maxRecDepth 30000 in
private theorem p1925 : Good weight ⟨34,23,10847001,10859636⟩ := move_good p1924 34

set_option maxRecDepth 30000 in
private theorem p1926 : Good weight ⟨33,23,10859468,10895890⟩ := move_good p1782 33

set_option maxRecDepth 30000 in
private theorem p1927 : Good weight ⟨34,23,10839354,10859636⟩ := join_good p1922 p1925

set_option maxRecDepth 30000 in
private theorem p1928 : Good weight ⟨34,23,10839354,10895890⟩ := join_good p1927 p1926

set_option maxRecDepth 30000 in
private theorem p1929 : Good weight ⟨35,24,13780653,13837189⟩ := move_good p1928 35

set_option maxRecDepth 30000 in
private theorem p1930 : Good weight ⟨32,22,9125161,9164656⟩ := move_good p1479 32

set_option maxRecDepth 30000 in
private theorem p1931 : Good weight ⟨33,23,11291351,11330846⟩ := move_good p1930 33

set_option maxRecDepth 30000 in
private theorem p1932 : Good weight ⟨34,24,13822906,13862401⟩ := move_good p1931 34

set_option maxRecDepth 30000 in
private theorem p1933 : Good weight ⟨33,23,10897516,10977612⟩ := move_good p1785 33

set_option maxRecDepth 30000 in
private theorem p1934 : Good weight ⟨35,24,13838815,13918911⟩ := move_good p1933 35

set_option maxRecDepth 30000 in
private theorem p1935 : Good weight ⟨32,22,9204633,9235698⟩ := move_good p1501 32

set_option maxRecDepth 30000 in
private theorem p1936 : Good weight ⟨33,23,11370823,11401888⟩ := move_good p1935 33

set_option maxRecDepth 30000 in
private theorem p1937 : Good weight ⟨34,24,13902378,13933443⟩ := move_good p1936 34

set_option maxRecDepth 30000 in
private theorem p1938 : Good weight ⟨35,24,13929701,17449007⟩ := move_good p1812 35

set_option maxRecDepth 30000 in
private theorem p1939 : Good weight ⟨35,24,13540874,13592982⟩ := join_good p1903 p1905

set_option maxRecDepth 30000 in
private theorem p1940 : Good weight ⟨35,24,13540874,13603259⟩ := join_good p1939 p1906

set_option maxRecDepth 30000 in
private theorem p1941 : Good weight ⟨35,24,13540874,13611156⟩ := join_good p1940 p1909

set_option maxRecDepth 30000 in
private theorem p1942 : Good weight ⟨35,24,13540874,13621835⟩ := join_good p1941 p1910

set_option maxRecDepth 30000 in
private theorem p1943 : Good weight ⟨35,24,13540874,13636282⟩ := join_good p1942 p1912

set_option maxRecDepth 30000 in
private theorem p1944 : Good weight ⟨35,24,13540874,13638618⟩ := join_good p1943 p1914

set_option maxRecDepth 30000 in
private theorem p1945 : Good weight ⟨35,24,13540874,13660430⟩ := join_good p1944 p1916

set_option maxRecDepth 30000 in
private theorem p1946 : Good weight ⟨35,24,13540874,13669650⟩ := join_good p1945 p1918

set_option maxRecDepth 30000 in
private theorem p1947 : Good weight ⟨35,24,13540874,13684130⟩ := join_good p1946 p1920

set_option maxRecDepth 30000 in
private theorem p1948 : Good weight ⟨35,24,13540874,13819566⟩ := join_good p1947 p1921

set_option maxRecDepth 30000 in
private theorem p1949 : Good weight ⟨35,24,13540874,13837189⟩ := join_good p1948 p1929

set_option maxRecDepth 30000 in
private theorem p1950 : Good weight ⟨35,24,13540874,13862401⟩ := join_good p1949 p1932

set_option maxRecDepth 30000 in
private theorem p1951 : Good weight ⟨35,24,13540874,13918911⟩ := join_good p1950 p1934

set_option maxRecDepth 30000 in
private theorem p1952 : Good weight ⟨35,24,13540874,13933443⟩ := join_good p1951 p1937

set_option maxRecDepth 30000 in
private theorem p1953 : Good weight ⟨35,24,13540874,17449007⟩ := join_good p1952 p1938

set_option maxRecDepth 30000 in
private theorem p1954 : Good weight ⟨36,24,14229220,20822225⟩ := move_good p1814 36

set_option maxRecDepth 30000 in
private theorem p1955 : Good weight ⟨36,24,13540874,20822225⟩ := join_good p1953 p1954

set_option maxRecDepth 30000 in
private theorem p1956 : Good weight ⟨37,24,14720673,24593600⟩ := move_good p1816 37

set_option maxRecDepth 30000 in
private theorem p1957 : Good weight ⟨37,24,13540874,24593600⟩ := join_good p1955 p1956

set_option maxRecDepth 30000 in
private theorem p1958 : Good weight ⟨38,24,15266009,28758756⟩ := move_good p1818 38

set_option maxRecDepth 30000 in
private theorem p1959 : Good weight ⟨38,24,13540874,28758756⟩ := join_good p1957 p1958

set_option maxRecDepth 30000 in
private theorem p1960 : Good weight ⟨39,24,15460415,32948252⟩ := move_good p1820 39

set_option maxRecDepth 30000 in
private theorem p1961 : Good weight ⟨39,24,13540874,32948252⟩ := join_good p1959 p1960

set_option maxRecDepth 30000 in
private theorem p1962 : Good weight ⟨40,24,16533666,38255837⟩ := move_good p1822 40

set_option maxRecDepth 30000 in
private theorem p1963 : Good weight ⟨40,24,13540874,38255837⟩ := join_good p1961 p1962

set_option maxRecDepth 30000 in
private theorem p1964 : Good weight ⟨41,24,16769602,43486768⟩ := move_good p1824 41

set_option maxRecDepth 30000 in
private theorem p1965 : Good weight ⟨41,24,13540874,43486768⟩ := join_good p1963 p1964

set_option maxRecDepth 30000 in
private theorem p1966 : Good weight ⟨42,24,17263979,49221783⟩ := move_good p1826 42

set_option maxRecDepth 30000 in
private theorem p1967 : Good weight ⟨42,24,13540874,49221783⟩ := join_good p1965 p1966

set_option maxRecDepth 30000 in
private theorem p1968 : Good weight ⟨43,24,17522732,54961479⟩ := move_good p1828 43

set_option maxRecDepth 30000 in
private theorem p1969 : Good weight ⟨43,24,13540874,54961479⟩ := join_good p1967 p1968

set_option maxRecDepth 30000 in
private theorem p1970 : Good weight ⟨44,24,19247233,62150786⟩ := move_good p1830 44

set_option maxRecDepth 30000 in
private theorem p1971 : Good weight ⟨44,24,13540874,62150786⟩ := join_good p1969 p1970

set_option maxRecDepth 30000 in
private theorem p1972 : Good weight ⟨45,24,21292458,70779650⟩ := move_good p1832 45

set_option maxRecDepth 30000 in
private theorem p1973 : Good weight ⟨45,24,13540874,70779650⟩ := join_good p1971 p1972

set_option maxRecDepth 30000 in
private theorem p1974 : Good weight ⟨46,24,22051893,79807347⟩ := move_good p1834 46

set_option maxRecDepth 30000 in
private theorem p1975 : Good weight ⟨46,24,13540874,79807347⟩ := join_good p1973 p1974

set_option maxRecDepth 30000 in
private theorem p1976 : Good weight ⟨47,24,22446979,89201614⟩ := move_good p1836 47

set_option maxRecDepth 30000 in
private theorem p1977 : Good weight ⟨47,24,13540874,89201614⟩ := join_good p1975 p1976

set_option maxRecDepth 30000 in
private theorem p1978 : Good weight ⟨48,24,23268800,98929540⟩ := move_good p1838 48

set_option maxRecDepth 30000 in
private theorem p1979 : Good weight ⟨48,24,13540874,98929540⟩ := join_good p1977 p1978

set_option maxRecDepth 30000 in
private theorem p1980 : Good weight ⟨49,24,24583438,109454499⟩ := move_good p1840 49

set_option maxRecDepth 30000 in
private theorem p1981 : Good weight ⟨49,24,13540874,109454499⟩ := join_good p1979 p1980

set_option maxRecDepth 30000 in
private theorem p1982 : Good weight ⟨50,24,25044246,120299449⟩ := move_good p1842 50

set_option maxRecDepth 30000 in
private theorem p1983 : Good weight ⟨50,24,13540874,120299449⟩ := join_good p1981 p1982

set_option maxRecDepth 30000 in
private theorem p1984 : Good weight ⟨51,24,27526427,132659620⟩ := move_good p1844 51

set_option maxRecDepth 30000 in
private theorem p1985 : Good weight ⟨51,24,13540874,132659620⟩ := join_good p1983 p1984

set_option maxRecDepth 30000 in
private theorem p1986 : Good weight ⟨52,24,29165362,147103410⟩ := move_good p1846 52

set_option maxRecDepth 30000 in
private theorem p1987 : Good weight ⟨52,24,13540874,147103410⟩ := join_good p1985 p1986

set_option maxRecDepth 30000 in
private theorem p1988 : Good weight ⟨53,24,30923196,161679122⟩ := move_good p1848 53

set_option maxRecDepth 30000 in
private theorem p1989 : Good weight ⟨53,24,13540874,161679122⟩ := join_good p1987 p1988

set_option maxRecDepth 30000 in
private theorem p1990 : Good weight ⟨54,24,32805545,178559029⟩ := move_good p1850 54

set_option maxRecDepth 30000 in
private theorem p1991 : Good weight ⟨54,24,13540874,178559029⟩ := join_good p1989 p1990

set_option maxRecDepth 30000 in
private theorem p1992 : Good weight ⟨55,24,33461654,195208593⟩ := move_good p1852 55

set_option maxRecDepth 30000 in
private theorem p1993 : Good weight ⟨55,24,13540874,195208593⟩ := join_good p1991 p1992

set_option maxRecDepth 30000 in
private theorem p1994 : Good weight ⟨56,24,35518983,234845087⟩ := move_good p1854 56

set_option maxRecDepth 30000 in
private theorem p1995 : Good weight ⟨56,24,13540874,234845087⟩ := join_good p1993 p1994

set_option maxRecDepth 30000 in
private theorem p1996 : Good weight ⟨57,24,36966900,256789659⟩ := move_good p1856 57

set_option maxRecDepth 30000 in
private theorem p1997 : Good weight ⟨57,24,13540874,256789659⟩ := join_good p1995 p1996

set_option maxRecDepth 30000 in
private theorem p1998 : Good weight ⟨58,24,37714435,278438962⟩ := move_good p1858 58

set_option maxRecDepth 30000 in
private theorem p1999 : Good weight ⟨58,24,13540874,278438962⟩ := join_good p1997 p1998

set_option maxRecDepth 30000 in
private theorem p2000 : Good weight ⟨59,24,41696947,302714667⟩ := move_good p1860 59

set_option maxRecDepth 30000 in
private theorem p2001 : Good weight ⟨59,24,13540874,302714667⟩ := join_good p1999 p2000

set_option maxRecDepth 30000 in
private theorem p2002 : Good weight ⟨60,24,48000377,334325783⟩ := move_good p1862 60

set_option maxRecDepth 30000 in
private theorem p2003 : Good weight ⟨60,24,13540874,334325783⟩ := join_good p2001 p2002

set_option maxRecDepth 30000 in
private theorem p2004 : Good weight ⟨61,24,49967368,366656978⟩ := move_good p1864 61

set_option maxRecDepth 30000 in
private theorem p2005 : Good weight ⟨61,24,13540874,366656978⟩ := join_good p2003 p2004

set_option maxRecDepth 30000 in
private theorem p2006 : Good weight ⟨62,24,50979756,398595993⟩ := move_good p1866 62

set_option maxRecDepth 30000 in
private theorem p2007 : Good weight ⟨62,24,13540874,398595993⟩ := join_good p2005 p2006

set_option maxRecDepth 30000 in
private theorem p2008 : Good weight ⟨63,24,53063565,433194308⟩ := move_good p1868 63

set_option maxRecDepth 30000 in
private theorem p2009 : Good weight ⟨63,24,13540874,433194308⟩ := join_good p2007 p2008

set_option maxRecDepth 30000 in
private theorem p2010 : Good weight ⟨64,24,61003455,474269188⟩ := move_good p1870 64

set_option maxRecDepth 30000 in
private theorem p2011 : Good weight ⟨64,24,13540874,474269188⟩ := join_good p2009 p2010

set_option maxRecDepth 30000 in
private theorem p2012 : Good weight ⟨65,24,64729726,516165708⟩ := move_good p1872 65

set_option maxRecDepth 30000 in
private theorem p2013 : Good weight ⟨65,24,13540874,516165708⟩ := join_good p2011 p2012

set_option maxRecDepth 30000 in
private theorem p2014 : Good weight ⟨66,24,71398099,567511053⟩ := move_good p1874 66

set_option maxRecDepth 30000 in
private theorem p2015 : Good weight ⟨66,24,13540874,567511053⟩ := join_good p2013 p2014

set_option maxRecDepth 30000 in
private theorem p2016 : Good weight ⟨67,24,72802917,616128020⟩ := move_good p1876 67

set_option maxRecDepth 30000 in
private theorem p2017 : Good weight ⟨67,24,13540874,616128020⟩ := join_good p2015 p2016

set_option maxRecDepth 30000 in
private theorem p2018 : Good weight ⟨68,24,75685914,668095286⟩ := move_good p1878 68

set_option maxRecDepth 30000 in
private theorem p2019 : Good weight ⟨68,24,13540874,668095286⟩ := join_good p2017 p2018

set_option maxRecDepth 30000 in
private theorem p2020 : Good weight ⟨69,24,80198036,721649920⟩ := move_good p1880 69

set_option maxRecDepth 30000 in
private theorem p2021 : Good weight ⟨69,24,13540874,721649920⟩ := join_good p2019 p2020

set_option maxRecDepth 30000 in
private theorem p2022 : Good weight ⟨70,24,86576430,782968693⟩ := move_good p1882 70

set_option maxRecDepth 30000 in
private theorem p2023 : Good weight ⟨70,24,13540874,782968693⟩ := join_good p2021 p2022

set_option maxRecDepth 30000 in
private theorem p2024 : Good weight ⟨71,24,91642063,847418539⟩ := move_good p1884 71

set_option maxRecDepth 30000 in
private theorem p2025 : Good weight ⟨71,24,13540874,847418539⟩ := join_good p2023 p2024

set_option maxRecDepth 30000 in
private theorem p2026 : Good weight ⟨72,24,96958139,914114152⟩ := move_good p1886 72

set_option maxRecDepth 30000 in
private theorem p2027 : Good weight ⟨72,24,13540874,914114152⟩ := join_good p2025 p2026

set_option maxRecDepth 30000 in
private theorem p2028 : Good weight ⟨73,24,100645330,984689890⟩ := move_good p1888 73

set_option maxRecDepth 30000 in
private theorem p2029 : Good weight ⟨73,24,13540874,984689890⟩ := join_good p2027 p2028

set_option maxRecDepth 30000 in
private theorem p2030 : Good weight ⟨74,24,106396923,1055467054⟩ := move_good p1890 74

set_option maxRecDepth 30000 in
private theorem p2031 : Good weight ⟨74,24,13540874,1055467054⟩ := join_good p2029 p2030

set_option maxRecDepth 30000 in
private theorem p2032 : Good weight ⟨75,24,114490889,1135673853⟩ := move_good p1892 75

set_option maxRecDepth 30000 in
private theorem p2033 : Good weight ⟨75,24,13540874,1135673853⟩ := join_good p2031 p2032

set_option maxRecDepth 30000 in
private theorem p2034 : Good weight ⟨76,24,118725742,1218404437⟩ := move_good p1894 76

set_option maxRecDepth 30000 in
private theorem p2035 : Good weight ⟨76,24,13540874,1218404437⟩ := join_good p2033 p2034

set_option maxRecDepth 30000 in
private theorem p2036 : Good weight ⟨77,24,127583956,1300392416⟩ := move_good p1896 77

set_option maxRecDepth 30000 in
private theorem p2037 : Good weight ⟨77,24,13540874,1300392416⟩ := join_good p2035 p2036

set_option maxRecDepth 30000 in
private theorem p2038 : Good weight ⟨78,24,139412005,1398892674⟩ := move_good p1898 78

set_option maxRecDepth 30000 in
private theorem p2039 : Good weight ⟨78,24,13540874,1398892674⟩ := join_good p2037 p2038

set_option maxRecDepth 30000 in
private theorem p2040 : Good weight ⟨79,24,141881619,1490960632⟩ := move_good p1900 79

set_option maxRecDepth 30000 in
private theorem p2041 : Good weight ⟨79,24,13540874,1490960632⟩ := join_good p2039 p2040

set_option maxRecDepth 30000 in
private theorem p2042 : Good weight ⟨35,25,16610951,16760865⟩ := move_good p1921 35

set_option maxRecDepth 30000 in
private theorem p2043 : Good weight ⟨34,24,13519957,13533084⟩ := move_good p1731 34

set_option maxRecDepth 30000 in
private theorem p2044 : Good weight ⟨36,25,16760775,16773902⟩ := move_good p2043 36

set_option maxRecDepth 30000 in
private theorem p2045 : Good weight ⟨35,25,16764205,16803700⟩ := move_good p1932 35

set_option maxRecDepth 30000 in
private theorem p2046 : Good weight ⟨36,25,16781692,20689825⟩ := move_good p1953 36

set_option maxRecDepth 30000 in
private theorem p2047 : Good weight ⟨36,25,16610951,16773902⟩ := join_good p2042 p2044

set_option maxRecDepth 30000 in
private theorem p2048 : Good weight ⟨36,25,16610951,16803700⟩ := join_good p2047 p2045

set_option maxRecDepth 30000 in
private theorem p2049 : Good weight ⟨36,25,16610951,20689825⟩ := join_good p2048 p2046

set_option maxRecDepth 30000 in
private theorem p2050 : Good weight ⟨37,25,17273145,24554496⟩ := move_good p1955 37

set_option maxRecDepth 30000 in
private theorem p2051 : Good weight ⟨37,25,16610951,24554496⟩ := join_good p2049 p2050

set_option maxRecDepth 30000 in
private theorem p2052 : Good weight ⟨38,25,17818481,28871207⟩ := move_good p1957 38

set_option maxRecDepth 30000 in
private theorem p2053 : Good weight ⟨38,25,16610951,28871207⟩ := join_good p2051 p2052

set_option maxRecDepth 30000 in
private theorem p2054 : Good weight ⟨39,25,18012887,33230769⟩ := move_good p1959 39

set_option maxRecDepth 30000 in
private theorem p2055 : Good weight ⟨39,25,16610951,33230769⟩ := join_good p2053 p2054

set_option maxRecDepth 30000 in
private theorem p2056 : Good weight ⟨40,25,19086138,38493516⟩ := move_good p1961 40

set_option maxRecDepth 30000 in
private theorem p2057 : Good weight ⟨40,25,16610951,38493516⟩ := join_good p2055 p2056

set_option maxRecDepth 30000 in
private theorem p2058 : Good weight ⟨41,25,19322074,44037037⟩ := move_good p1963 41

set_option maxRecDepth 30000 in
private theorem p2059 : Good weight ⟨41,25,16610951,44037037⟩ := join_good p2057 p2058

set_option maxRecDepth 30000 in
private theorem p2060 : Good weight ⟨42,25,19816451,49762345⟩ := move_good p1965 42

set_option maxRecDepth 30000 in
private theorem p2061 : Good weight ⟨42,25,16610951,49762345⟩ := join_good p2059 p2060

set_option maxRecDepth 30000 in
private theorem p2062 : Good weight ⟨43,25,20075204,55756113⟩ := move_good p1967 43

set_option maxRecDepth 30000 in
private theorem p2063 : Good weight ⟨43,25,16610951,55756113⟩ := join_good p2061 p2062

set_option maxRecDepth 30000 in
private theorem p2064 : Good weight ⟨44,25,21799705,63220310⟩ := move_good p1969 44

set_option maxRecDepth 30000 in
private theorem p2065 : Good weight ⟨44,25,16610951,63220310⟩ := join_good p2063 p2064

set_option maxRecDepth 30000 in
private theorem p2066 : Good weight ⟨45,25,23844930,72454842⟩ := move_good p1971 45

set_option maxRecDepth 30000 in
private theorem p2067 : Good weight ⟨45,25,16610951,72454842⟩ := join_good p2065 p2066

set_option maxRecDepth 30000 in
private theorem p2068 : Good weight ⟨46,25,24604365,81843141⟩ := move_good p1973 46

set_option maxRecDepth 30000 in
private theorem p2069 : Good weight ⟨46,25,16610951,81843141⟩ := join_good p2067 p2068

set_option maxRecDepth 30000 in
private theorem p2070 : Good weight ⟨47,25,24999451,91265924⟩ := move_good p1975 47

set_option maxRecDepth 30000 in
private theorem p2071 : Good weight ⟨47,25,16610951,91265924⟩ := join_good p2069 p2070

set_option maxRecDepth 30000 in
private theorem p2072 : Good weight ⟨48,25,25821272,101482012⟩ := move_good p1977 48

set_option maxRecDepth 30000 in
private theorem p2073 : Good weight ⟨48,25,16610951,101482012⟩ := join_good p2071 p2072

set_option maxRecDepth 30000 in
private theorem p2074 : Good weight ⟨49,25,27135910,112524576⟩ := move_good p1979 49

set_option maxRecDepth 30000 in
private theorem p2075 : Good weight ⟨49,25,16610951,112524576⟩ := join_good p2073 p2074

set_option maxRecDepth 30000 in
private theorem p2076 : Good weight ⟨50,25,27596718,123510343⟩ := move_good p1981 50

set_option maxRecDepth 30000 in
private theorem p2077 : Good weight ⟨50,25,16610951,123510343⟩ := join_good p2075 p2076

set_option maxRecDepth 30000 in
private theorem p2078 : Good weight ⟨51,25,30078899,136837474⟩ := move_good p1983 51

set_option maxRecDepth 30000 in
private theorem p2079 : Good weight ⟨51,25,16610951,136837474⟩ := join_good p2077 p2078

set_option maxRecDepth 30000 in
private theorem p2080 : Good weight ⟨52,25,31717834,150836580⟩ := move_good p1985 52

set_option maxRecDepth 30000 in
private theorem p2081 : Good weight ⟨52,25,16610951,150836580⟩ := join_good p2079 p2080

set_option maxRecDepth 30000 in
private theorem p2082 : Good weight ⟨53,25,33475668,167038204⟩ := move_good p1987 53

set_option maxRecDepth 30000 in
private theorem p2083 : Good weight ⟨53,25,16610951,167038204⟩ := join_good p2081 p2082

set_option maxRecDepth 30000 in
private theorem p2084 : Good weight ⟨54,25,35358017,183496265⟩ := move_good p1989 54

set_option maxRecDepth 30000 in
private theorem p2085 : Good weight ⟨54,25,16610951,183496265⟩ := join_good p2083 p2084

set_option maxRecDepth 30000 in
private theorem p2086 : Good weight ⟨55,25,36014126,201032281⟩ := move_good p1991 55

set_option maxRecDepth 30000 in
private theorem p2087 : Good weight ⟨55,25,16610951,201032281⟩ := join_good p2085 p2086

set_option maxRecDepth 30000 in
private theorem p2088 : Good weight ⟨56,25,38071455,219739174⟩ := move_good p1993 56

set_option maxRecDepth 30000 in
private theorem p2089 : Good weight ⟨56,25,16610951,219739174⟩ := join_good p2087 p2088

set_option maxRecDepth 30000 in
private theorem p2090 : Good weight ⟨57,25,39519372,260823585⟩ := move_good p1995 57

set_option maxRecDepth 30000 in
private theorem p2091 : Good weight ⟨57,25,16610951,260823585⟩ := join_good p2089 p2090

set_option maxRecDepth 30000 in
private theorem p2092 : Good weight ⟨58,25,40266907,283515692⟩ := move_good p1997 58

set_option maxRecDepth 30000 in
private theorem p2093 : Good weight ⟨58,25,16610951,283515692⟩ := join_good p2091 p2092

set_option maxRecDepth 30000 in
private theorem p2094 : Good weight ⟨59,25,44249419,309147507⟩ := move_good p1999 59

set_option maxRecDepth 30000 in
private theorem p2095 : Good weight ⟨59,25,16610951,309147507⟩ := join_good p2093 p2094

set_option maxRecDepth 30000 in
private theorem p2096 : Good weight ⟨60,25,50552849,339726642⟩ := move_good p2001 60

set_option maxRecDepth 30000 in
private theorem p2097 : Good weight ⟨60,25,16610951,339726642⟩ := join_good p2095 p2096

set_option maxRecDepth 30000 in
private theorem p2098 : Good weight ⟨61,25,52519840,373304749⟩ := move_good p2003 61

set_option maxRecDepth 30000 in
private theorem p2099 : Good weight ⟨61,25,16610951,373304749⟩ := join_good p2097 p2098

set_option maxRecDepth 30000 in
private theorem p2100 : Good weight ⟨62,25,53532228,406648332⟩ := move_good p2005 62

set_option maxRecDepth 30000 in
private theorem p2101 : Good weight ⟨62,25,16610951,406648332⟩ := join_good p2099 p2100

set_option maxRecDepth 30000 in
private theorem p2102 : Good weight ⟨63,25,55616037,440671156⟩ := move_good p2007 63

set_option maxRecDepth 30000 in
private theorem p2103 : Good weight ⟨63,25,16610951,440671156⟩ := join_good p2101 p2102

set_option maxRecDepth 30000 in
private theorem p2104 : Good weight ⟨64,25,63555927,483209361⟩ := move_good p2009 64

set_option maxRecDepth 30000 in
private theorem p2105 : Good weight ⟨64,25,16610951,483209361⟩ := join_good p2103 p2104

set_option maxRecDepth 30000 in
private theorem p2106 : Good weight ⟨65,25,67282198,528010512⟩ := move_good p2011 65

set_option maxRecDepth 30000 in
private theorem p2107 : Good weight ⟨65,25,16610951,528010512⟩ := join_good p2105 p2106

set_option maxRecDepth 30000 in
private theorem p2108 : Good weight ⟨66,25,73950571,576575405⟩ := move_good p2013 66

set_option maxRecDepth 30000 in
private theorem p2109 : Good weight ⟨66,25,16610951,576575405⟩ := join_good p2107 p2108

set_option maxRecDepth 30000 in
private theorem p2110 : Good weight ⟨67,25,75355389,629325568⟩ := move_good p2015 67

set_option maxRecDepth 30000 in
private theorem p2111 : Good weight ⟨67,25,16610951,629325568⟩ := join_good p2109 p2110

set_option maxRecDepth 30000 in
private theorem p2112 : Good weight ⟨68,25,78238386,680825532⟩ := move_good p2017 68

set_option maxRecDepth 30000 in
private theorem p2113 : Good weight ⟨68,25,16610951,680825532⟩ := join_good p2111 p2112

set_option maxRecDepth 30000 in
private theorem p2114 : Good weight ⟨69,25,82750508,737304920⟩ := move_good p2019 69

set_option maxRecDepth 30000 in
private theorem p2115 : Good weight ⟨69,25,16610951,737304920⟩ := join_good p2113 p2114

set_option maxRecDepth 30000 in
private theorem p2116 : Good weight ⟨70,25,89128902,797237948⟩ := move_good p2021 70

set_option maxRecDepth 30000 in
private theorem p2117 : Good weight ⟨70,25,16610951,797237948⟩ := join_good p2115 p2116

set_option maxRecDepth 30000 in
private theorem p2118 : Good weight ⟨71,25,94194535,863622354⟩ := move_good p2023 71

set_option maxRecDepth 30000 in
private theorem p2119 : Good weight ⟨71,25,16610951,863622354⟩ := join_good p2117 p2118

set_option maxRecDepth 30000 in
private theorem p2120 : Good weight ⟨72,25,99510611,933388276⟩ := move_good p2025 72

set_option maxRecDepth 30000 in
private theorem p2121 : Good weight ⟨72,25,16610951,933388276⟩ := join_good p2119 p2120

set_option maxRecDepth 30000 in
private theorem p2122 : Good weight ⟨73,25,103197802,1003771080⟩ := move_good p2027 73

set_option maxRecDepth 30000 in
private theorem p2123 : Good weight ⟨73,25,16610951,1003771080⟩ := join_good p2121 p2122

set_option maxRecDepth 30000 in
private theorem p2124 : Good weight ⟨74,25,108949395,1080098411⟩ := move_good p2029 74

set_option maxRecDepth 30000 in
private theorem p2125 : Good weight ⟨74,25,16610951,1080098411⟩ := join_good p2123 p2124

set_option maxRecDepth 30000 in
private theorem p2126 : Good weight ⟨75,25,117043361,1158969541⟩ := move_good p2031 75

set_option maxRecDepth 30000 in
private theorem p2127 : Good weight ⟨75,25,16610951,1158969541⟩ := join_good p2125 p2126

set_option maxRecDepth 30000 in
private theorem p2128 : Good weight ⟨76,25,121278214,1243411193⟩ := move_good p2033 76

set_option maxRecDepth 30000 in
private theorem p2129 : Good weight ⟨76,25,16610951,1243411193⟩ := join_good p2127 p2128

set_option maxRecDepth 30000 in
private theorem p2130 : Good weight ⟨77,25,130136428,1334999991⟩ := move_good p2035 77

set_option maxRecDepth 30000 in
private theorem p2131 : Good weight ⟨77,25,16610951,1334999991⟩ := join_good p2129 p2130

set_option maxRecDepth 30000 in
private theorem p2132 : Good weight ⟨78,25,141964477,1428816019⟩ := move_good p2037 78

set_option maxRecDepth 30000 in
private theorem p2133 : Good weight ⟨78,25,16610951,1428816019⟩ := join_good p2131 p2132

set_option maxRecDepth 30000 in
private theorem p2134 : Good weight ⟨35,25,16581027,16610949⟩ := move_good p1918 35

set_option maxRecDepth 30000 in
private theorem p2135 : Good weight ⟨36,26,19821845,19851767⟩ := move_good p2134 36

set_option maxRecDepth 30000 in
private theorem p2136 : Good weight ⟨34,24,13160286,13183238⟩ := move_good p1904 34

set_option maxRecDepth 30000 in
private theorem p2137 : Good weight ⟨35,25,16101585,16124537⟩ := move_good p2136 35

set_option maxRecDepth 30000 in
private theorem p2138 : Good weight ⟨37,26,19833856,19856808⟩ := move_good p2137 37

set_option maxRecDepth 30000 in
private theorem p2139 : Good weight ⟨36,26,19851769,20001683⟩ := move_good p2042 36

set_option maxRecDepth 30000 in
private theorem p2140 : Good weight ⟨33,23,10774487,10807401⟩ := move_good p1762 33

set_option maxRecDepth 30000 in
private theorem p2141 : Good weight ⟨34,24,13306042,13338956⟩ := move_good p2140 34

set_option maxRecDepth 30000 in
private theorem p2142 : Good weight ⟨35,25,16247341,16280255⟩ := move_good p2141 35

set_option maxRecDepth 30000 in
private theorem p2143 : Good weight ⟨37,26,19979612,20012526⟩ := move_good p2142 37

set_option maxRecDepth 30000 in
private theorem p2144 : Good weight ⟨36,26,20005023,20044518⟩ := move_good p2045 36

set_option maxRecDepth 30000 in
private theorem p2145 : Good weight ⟨34,24,13370909,13391021⟩ := move_good p1922 34

set_option maxRecDepth 30000 in
private theorem p2146 : Good weight ⟨35,25,16312208,16332320⟩ := move_good p2145 35

set_option maxRecDepth 30000 in
private theorem p2147 : Good weight ⟨37,26,20044479,20064591⟩ := move_good p2146 37

set_option maxRecDepth 30000 in
private theorem p2148 : Good weight ⟨32,22,9164658,9204631⟩ := move_good p1486 32

set_option maxRecDepth 30000 in
private theorem p2149 : Good weight ⟨33,23,11330848,11370821⟩ := move_good p2148 33

set_option maxRecDepth 30000 in
private theorem p2150 : Good weight ⟨34,24,13862403,13902376⟩ := move_good p2149 34

set_option maxRecDepth 30000 in
private theorem p2151 : Good weight ⟨35,25,16803702,16843675⟩ := move_good p2150 35

set_option maxRecDepth 30000 in
private theorem p2152 : Good weight ⟨36,26,20044520,20084493⟩ := move_good p2151 36

set_option maxRecDepth 30000 in
private theorem p2153 : Good weight ⟨34,24,13391023,13427445⟩ := move_good p1926 34

set_option maxRecDepth 30000 in
private theorem p2154 : Good weight ⟨35,25,16332322,16368744⟩ := move_good p2153 35

set_option maxRecDepth 30000 in
private theorem p2155 : Good weight ⟨37,26,20064593,20101015⟩ := move_good p2154 37

set_option maxRecDepth 30000 in
private theorem p2156 : Good weight ⟨35,25,16843677,16874742⟩ := move_good p1937 35

set_option maxRecDepth 30000 in
private theorem p2157 : Good weight ⟨36,26,20084495,20115560⟩ := move_good p2156 36

set_option maxRecDepth 30000 in
private theorem p2158 : Good weight ⟨34,24,13429071,13509167⟩ := move_good p1933 34

set_option maxRecDepth 30000 in
private theorem p2159 : Good weight ⟨35,25,16370370,16450466⟩ := move_good p2158 35

set_option maxRecDepth 30000 in
private theorem p2160 : Good weight ⟨34,24,13201414,13226538⟩ := move_good p1911 34

set_option maxRecDepth 30000 in
private theorem p2161 : Good weight ⟨36,25,16442232,16467356⟩ := move_good p2160 36

set_option maxRecDepth 30000 in
private theorem p2162 : Good weight ⟨35,25,16461256,16474383⟩ := move_good p2043 35

set_option maxRecDepth 30000 in
private theorem p2163 : Good weight ⟨34,24,13226540,13250686⟩ := move_good p1915 34

set_option maxRecDepth 30000 in
private theorem p2164 : Good weight ⟨36,25,16467358,16491504⟩ := move_good p2163 36

set_option maxRecDepth 30000 in
private theorem p2165 : Good weight ⟨35,25,16482173,16517545⟩ := move_good p1903 35

set_option maxRecDepth 30000 in
private theorem p2166 : Good weight ⟨32,22,8576643,8588809⟩ := move_good p1779 32

set_option maxRecDepth 30000 in
private theorem p2167 : Good weight ⟨33,23,10742833,10754999⟩ := move_good p2166 33

set_option maxRecDepth 30000 in
private theorem p2168 : Good weight ⟨34,24,13274388,13286554⟩ := move_good p2167 34

set_option maxRecDepth 30000 in
private theorem p2169 : Good weight ⟨36,25,16515206,16527372⟩ := move_good p2168 36

set_option maxRecDepth 30000 in
private theorem p2170 : Good weight ⟨35,25,16525278,16544558⟩ := move_good p1906 35

set_option maxRecDepth 30000 in
private theorem p2171 : Good weight ⟨33,23,10755001,10774485⟩ := move_good p1757 33

set_option maxRecDepth 30000 in
private theorem p2172 : Good weight ⟨34,24,13286556,13306040⟩ := move_good p2171 34

set_option maxRecDepth 30000 in
private theorem p2173 : Good weight ⟨36,25,16527374,16546858⟩ := move_good p2172 36

set_option maxRecDepth 30000 in
private theorem p2174 : Good weight ⟨35,25,16544560,16563134⟩ := move_good p1910 35

set_option maxRecDepth 30000 in
private theorem p2175 : Good weight ⟨36,25,16546860,16579774⟩ := move_good p2141 36

set_option maxRecDepth 30000 in
private theorem p2176 : Good weight ⟨35,25,16563136,16579917⟩ := move_good p1914 35

set_option maxRecDepth 30000 in
private theorem p2177 : Good weight ⟨36,25,16370370,16467356⟩ := join_good p2159 p2161

set_option maxRecDepth 30000 in
private theorem p2178 : Good weight ⟨36,25,16370370,16474383⟩ := join_good p2177 p2162

set_option maxRecDepth 30000 in
private theorem p2179 : Good weight ⟨36,25,16370370,16491504⟩ := join_good p2178 p2164

set_option maxRecDepth 30000 in
private theorem p2180 : Good weight ⟨36,25,16370370,16517545⟩ := join_good p2179 p2165

set_option maxRecDepth 30000 in
private theorem p2181 : Good weight ⟨36,25,16370370,16527372⟩ := join_good p2180 p2169

set_option maxRecDepth 30000 in
private theorem p2182 : Good weight ⟨36,25,16370370,16544558⟩ := join_good p2181 p2170

set_option maxRecDepth 30000 in
private theorem p2183 : Good weight ⟨36,25,16370370,16546858⟩ := join_good p2182 p2173

set_option maxRecDepth 30000 in
private theorem p2184 : Good weight ⟨36,25,16370370,16563134⟩ := join_good p2183 p2174

set_option maxRecDepth 30000 in
private theorem p2185 : Good weight ⟨36,25,16370370,16579774⟩ := join_good p2184 p2175

set_option maxRecDepth 30000 in
private theorem p2186 : Good weight ⟨36,25,16370370,16579917⟩ := join_good p2185 p2176

set_option maxRecDepth 30000 in
private theorem p2187 : Good weight ⟨37,26,20102641,20312188⟩ := move_good p2186 37

set_option maxRecDepth 30000 in
private theorem p2188 : Good weight ⟨30,20,5821129,5832849⟩ := by
  have eq : flip weight ⟨30,10,2164982,2176702⟩ = ⟨30,20,5821129,5832849⟩ := by decide +kernel
  exact eq ▸ flip_good p260

set_option maxRecDepth 30000 in
private theorem p2189 : Good weight ⟨31,21,7376550,7388270⟩ := move_good p2188 31

set_option maxRecDepth 30000 in
private theorem p2190 : Good weight ⟨32,22,9430235,9441955⟩ := move_good p2189 32

set_option maxRecDepth 30000 in
private theorem p2191 : Good weight ⟨33,23,11596425,11608145⟩ := move_good p2190 33

set_option maxRecDepth 30000 in
private theorem p2192 : Good weight ⟨34,24,14127980,14139700⟩ := move_good p2191 34

set_option maxRecDepth 30000 in
private theorem p2193 : Good weight ⟨35,25,17069279,17080999⟩ := move_good p2192 35

set_option maxRecDepth 30000 in
private theorem p2194 : Good weight ⟨36,26,20310097,20321817⟩ := move_good p2193 36

set_option maxRecDepth 30000 in
private theorem p2195 : Good weight ⟨37,26,20313298,20343220⟩ := move_good p2134 37

set_option maxRecDepth 30000 in
private theorem p2196 : Good weight ⟨30,20,5832851,5859253⟩ := by
  have eq : flip weight ⟨30,10,2138578,2164980⟩ = ⟨30,20,5832851,5859253⟩ := by decide +kernel
  exact eq ▸ flip_good p257

set_option maxRecDepth 30000 in
private theorem p2197 : Good weight ⟨31,21,7388272,7414674⟩ := move_good p2196 31

set_option maxRecDepth 30000 in
private theorem p2198 : Good weight ⟨32,22,9441957,9468359⟩ := move_good p2197 32

set_option maxRecDepth 30000 in
private theorem p2199 : Good weight ⟨33,23,11608147,11634549⟩ := move_good p2198 33

set_option maxRecDepth 30000 in
private theorem p2200 : Good weight ⟨34,24,14139702,14166104⟩ := move_good p2199 34

set_option maxRecDepth 30000 in
private theorem p2201 : Good weight ⟨35,25,17081001,17107403⟩ := move_good p2200 35

set_option maxRecDepth 30000 in
private theorem p2202 : Good weight ⟨36,26,20321819,20348221⟩ := move_good p2201 36

set_option maxRecDepth 30000 in
private theorem p2203 : Good weight ⟨37,26,20343222,24422096⟩ := move_good p2049 37

set_option maxRecDepth 30000 in
private theorem p2204 : Good weight ⟨37,26,19821845,19856808⟩ := join_good p2135 p2138

set_option maxRecDepth 30000 in
private theorem p2205 : Good weight ⟨37,26,19821845,20001683⟩ := join_good p2204 p2139

set_option maxRecDepth 30000 in
private theorem p2206 : Good weight ⟨37,26,19821845,20012526⟩ := join_good p2205 p2143

set_option maxRecDepth 30000 in
private theorem p2207 : Good weight ⟨37,26,19821845,20044518⟩ := join_good p2206 p2144

set_option maxRecDepth 30000 in
private theorem p2208 : Good weight ⟨37,26,19821845,20064591⟩ := join_good p2207 p2147

set_option maxRecDepth 30000 in
private theorem p2209 : Good weight ⟨37,26,19821845,20084493⟩ := join_good p2208 p2152

set_option maxRecDepth 30000 in
private theorem p2210 : Good weight ⟨37,26,19821845,20101015⟩ := join_good p2209 p2155

set_option maxRecDepth 30000 in
private theorem p2211 : Good weight ⟨37,26,19821845,20115560⟩ := join_good p2210 p2157

set_option maxRecDepth 30000 in
private theorem p2212 : Good weight ⟨37,26,19821845,20312188⟩ := join_good p2211 p2187

set_option maxRecDepth 30000 in
private theorem p2213 : Good weight ⟨37,26,19821845,20321817⟩ := join_good p2212 p2194

set_option maxRecDepth 30000 in
private theorem p2214 : Good weight ⟨37,26,19821845,20343220⟩ := join_good p2213 p2195

set_option maxRecDepth 30000 in
private theorem p2215 : Good weight ⟨37,26,19821845,20348221⟩ := join_good p2214 p2202

set_option maxRecDepth 30000 in
private theorem p2216 : Good weight ⟨37,26,19821845,24422096⟩ := join_good p2215 p2203

set_option maxRecDepth 30000 in
private theorem p2217 : Good weight ⟨38,26,20888558,28832103⟩ := move_good p2051 38

set_option maxRecDepth 30000 in
private theorem p2218 : Good weight ⟨38,26,19821845,28832103⟩ := join_good p2216 p2217

set_option maxRecDepth 30000 in
private theorem p2219 : Good weight ⟨39,26,21082964,33343220⟩ := move_good p2053 39

set_option maxRecDepth 30000 in
private theorem p2220 : Good weight ⟨39,26,19821845,33343220⟩ := join_good p2218 p2219

set_option maxRecDepth 30000 in
private theorem p2221 : Good weight ⟨40,26,22156215,38776033⟩ := move_good p2055 40

set_option maxRecDepth 30000 in
private theorem p2222 : Good weight ⟨40,26,19821845,38776033⟩ := join_good p2220 p2221

set_option maxRecDepth 30000 in
private theorem p2223 : Good weight ⟨41,26,22392151,44274716⟩ := move_good p2057 41

set_option maxRecDepth 30000 in
private theorem p2224 : Good weight ⟨41,26,19821845,44274716⟩ := join_good p2222 p2223

set_option maxRecDepth 30000 in
private theorem p2225 : Good weight ⟨42,26,22886528,50312614⟩ := move_good p2059 42

set_option maxRecDepth 30000 in
private theorem p2226 : Good weight ⟨42,26,19821845,50312614⟩ := join_good p2224 p2225

set_option maxRecDepth 30000 in
private theorem p2227 : Good weight ⟨43,26,23145281,56296675⟩ := move_good p2061 43

set_option maxRecDepth 30000 in
private theorem p2228 : Good weight ⟨43,26,19821845,56296675⟩ := join_good p2226 p2227

set_option maxRecDepth 30000 in
private theorem p2229 : Good weight ⟨44,26,24869782,64014944⟩ := move_good p2063 44

set_option maxRecDepth 30000 in
private theorem p2230 : Good weight ⟨44,26,19821845,64014944⟩ := join_good p2228 p2229

set_option maxRecDepth 30000 in
private theorem p2231 : Good weight ⟨45,26,26915007,73524366⟩ := move_good p2065 45

set_option maxRecDepth 30000 in
private theorem p2232 : Good weight ⟨45,26,19821845,73524366⟩ := join_good p2230 p2231

set_option maxRecDepth 30000 in
private theorem p2233 : Good weight ⟨46,26,27674442,83518333⟩ := move_good p2067 46

set_option maxRecDepth 30000 in
private theorem p2234 : Good weight ⟨46,26,19821845,83518333⟩ := join_good p2232 p2233

set_option maxRecDepth 30000 in
private theorem p2235 : Good weight ⟨47,26,28069528,93301718⟩ := move_good p2069 47

set_option maxRecDepth 30000 in
private theorem p2236 : Good weight ⟨47,26,19821845,93301718⟩ := join_good p2234 p2235

set_option maxRecDepth 30000 in
private theorem p2237 : Good weight ⟨48,26,28891349,103546322⟩ := move_good p2071 48

set_option maxRecDepth 30000 in
private theorem p2238 : Good weight ⟨48,26,19821845,103546322⟩ := join_good p2236 p2237

set_option maxRecDepth 30000 in
private theorem p2239 : Good weight ⟨49,26,30205987,115077048⟩ := move_good p2073 49

set_option maxRecDepth 30000 in
private theorem p2240 : Good weight ⟨49,26,19821845,115077048⟩ := join_good p2238 p2239

set_option maxRecDepth 30000 in
private theorem p2241 : Good weight ⟨50,26,30666795,126580420⟩ := move_good p2075 50

set_option maxRecDepth 30000 in
private theorem p2242 : Good weight ⟨50,26,19821845,126580420⟩ := join_good p2240 p2241

set_option maxRecDepth 30000 in
private theorem p2243 : Good weight ⟨51,26,33148976,140048368⟩ := move_good p2077 51

set_option maxRecDepth 30000 in
private theorem p2244 : Good weight ⟨51,26,19821845,140048368⟩ := join_good p2242 p2243

set_option maxRecDepth 30000 in
private theorem p2245 : Good weight ⟨52,26,34787911,155014434⟩ := move_good p2079 52

set_option maxRecDepth 30000 in
private theorem p2246 : Good weight ⟨52,26,19821845,155014434⟩ := join_good p2244 p2245

set_option maxRecDepth 30000 in
private theorem p2247 : Good weight ⟨53,26,36545745,170771374⟩ := move_good p2081 53

set_option maxRecDepth 30000 in
private theorem p2248 : Good weight ⟨53,26,19821845,170771374⟩ := join_good p2246 p2247

set_option maxRecDepth 30000 in
private theorem p2249 : Good weight ⟨54,26,38428094,188855347⟩ := move_good p2083 54

set_option maxRecDepth 30000 in
private theorem p2250 : Good weight ⟨54,26,19821845,188855347⟩ := join_good p2248 p2249

set_option maxRecDepth 30000 in
private theorem p2251 : Good weight ⟨55,26,39084203,205969517⟩ := move_good p2085 55

set_option maxRecDepth 30000 in
private theorem p2252 : Good weight ⟨55,26,19821845,205969517⟩ := join_good p2250 p2251

set_option maxRecDepth 30000 in
private theorem p2253 : Good weight ⟨56,26,41141532,225562862⟩ := move_good p2087 56

set_option maxRecDepth 30000 in
private theorem p2254 : Good weight ⟨56,26,19821845,225562862⟩ := join_good p2252 p2253

set_option maxRecDepth 30000 in
private theorem p2255 : Good weight ⟨57,26,42589449,245717672⟩ := move_good p2089 57

set_option maxRecDepth 30000 in
private theorem p2256 : Good weight ⟨57,26,19821845,245717672⟩ := join_good p2254 p2255

set_option maxRecDepth 30000 in
private theorem p2257 : Good weight ⟨58,26,43336984,287549618⟩ := move_good p2091 58

set_option maxRecDepth 30000 in
private theorem p2258 : Good weight ⟨58,26,19821845,287549618⟩ := join_good p2256 p2257

set_option maxRecDepth 30000 in
private theorem p2259 : Good weight ⟨59,26,47319496,314224237⟩ := move_good p2093 59

set_option maxRecDepth 30000 in
private theorem p2260 : Good weight ⟨59,26,19821845,314224237⟩ := join_good p2258 p2259

set_option maxRecDepth 30000 in
private theorem p2261 : Good weight ⟨60,26,53622926,346159482⟩ := move_good p2095 60

set_option maxRecDepth 30000 in
private theorem p2262 : Good weight ⟨60,26,19821845,346159482⟩ := join_good p2260 p2261

set_option maxRecDepth 30000 in
private theorem p2263 : Good weight ⟨61,26,55589917,378705608⟩ := move_good p2097 61

set_option maxRecDepth 30000 in
private theorem p2264 : Good weight ⟨61,26,19821845,378705608⟩ := join_good p2262 p2263

set_option maxRecDepth 30000 in
private theorem p2265 : Good weight ⟨62,26,56602305,413296103⟩ := move_good p2099 62

set_option maxRecDepth 30000 in
private theorem p2266 : Good weight ⟨62,26,19821845,413296103⟩ := join_good p2264 p2265

set_option maxRecDepth 30000 in
private theorem p2267 : Good weight ⟨63,26,58686114,448723495⟩ := move_good p2101 63

set_option maxRecDepth 30000 in
private theorem p2268 : Good weight ⟨63,26,19821845,448723495⟩ := join_good p2266 p2267

set_option maxRecDepth 30000 in
private theorem p2269 : Good weight ⟨64,26,66626004,490686209⟩ := move_good p2103 64

set_option maxRecDepth 30000 in
private theorem p2270 : Good weight ⟨64,26,19821845,490686209⟩ := join_good p2268 p2269

set_option maxRecDepth 30000 in
private theorem p2271 : Good weight ⟨65,26,70352275,536950685⟩ := move_good p2105 65

set_option maxRecDepth 30000 in
private theorem p2272 : Good weight ⟨65,26,19821845,536950685⟩ := join_good p2270 p2271

set_option maxRecDepth 30000 in
private theorem p2273 : Good weight ⟨66,26,77020648,588420209⟩ := move_good p2107 66

set_option maxRecDepth 30000 in
private theorem p2274 : Good weight ⟨66,26,19821845,588420209⟩ := join_good p2272 p2273

set_option maxRecDepth 30000 in
private theorem p2275 : Good weight ⟨67,26,78425466,638389920⟩ := move_good p2109 67

set_option maxRecDepth 30000 in
private theorem p2276 : Good weight ⟨67,26,19821845,638389920⟩ := join_good p2274 p2275

set_option maxRecDepth 30000 in
private theorem p2277 : Good weight ⟨68,26,81308463,694023080⟩ := move_good p2111 68

set_option maxRecDepth 30000 in
private theorem p2278 : Good weight ⟨68,26,19821845,694023080⟩ := join_good p2276 p2277

set_option maxRecDepth 30000 in
private theorem p2279 : Good weight ⟨69,26,85820585,750035166⟩ := move_good p2113 69

set_option maxRecDepth 30000 in
private theorem p2280 : Good weight ⟨69,26,19821845,750035166⟩ := join_good p2278 p2279

set_option maxRecDepth 30000 in
private theorem p2281 : Good weight ⟨70,26,92198979,812892948⟩ := move_good p2115 70

set_option maxRecDepth 30000 in
private theorem p2282 : Good weight ⟨70,26,19821845,812892948⟩ := join_good p2280 p2281

set_option maxRecDepth 30000 in
private theorem p2283 : Good weight ⟨71,26,97264612,877891609⟩ := move_good p2117 71

set_option maxRecDepth 30000 in
private theorem p2284 : Good weight ⟨71,26,19821845,877891609⟩ := join_good p2282 p2283

set_option maxRecDepth 30000 in
private theorem p2285 : Good weight ⟨72,26,102580688,949592091⟩ := move_good p2119 72

set_option maxRecDepth 30000 in
private theorem p2286 : Good weight ⟨72,26,19821845,949592091⟩ := join_good p2284 p2285

set_option maxRecDepth 30000 in
private theorem p2287 : Good weight ⟨73,26,106267879,1023045204⟩ := move_good p2121 73

set_option maxRecDepth 30000 in
private theorem p2288 : Good weight ⟨73,26,19821845,1023045204⟩ := join_good p2286 p2287

set_option maxRecDepth 30000 in
private theorem p2289 : Good weight ⟨74,26,112019472,1099179601⟩ := move_good p2123 74

set_option maxRecDepth 30000 in
private theorem p2290 : Good weight ⟨74,26,19821845,1099179601⟩ := join_good p2288 p2289

set_option maxRecDepth 30000 in
private theorem p2291 : Good weight ⟨75,26,120113438,1183600898⟩ := move_good p2125 75

set_option maxRecDepth 30000 in
private theorem p2292 : Good weight ⟨75,26,19821845,1183600898⟩ := join_good p2290 p2291

set_option maxRecDepth 30000 in
private theorem p2293 : Good weight ⟨76,26,124348291,1266706881⟩ := move_good p2127 76

set_option maxRecDepth 30000 in
private theorem p2294 : Good weight ⟨76,26,19821845,1266706881⟩ := join_good p2292 p2293

set_option maxRecDepth 30000 in
private theorem p2295 : Good weight ⟨77,26,133206505,1360006747⟩ := move_good p2129 77

set_option maxRecDepth 30000 in
private theorem p2296 : Good weight ⟨77,26,19821845,1360006747⟩ := join_good p2294 p2295

set_option maxRecDepth 30000 in
private theorem p2297 : Good weight ⟨78,26,145034554,1463423594⟩ := move_good p2131 78

set_option maxRecDepth 30000 in
private theorem p2298 : Good weight ⟨78,26,19821845,1463423594⟩ := join_good p2296 p2297

set_option maxRecDepth 30000 in
private theorem p2299 : Good weight ⟨30,20,5778460,5821127⟩ := by
  have eq : flip weight ⟨30,10,2176704,2219371⟩ = ⟨30,20,5778460,5821127⟩ := by decide +kernel
  exact eq ▸ flip_good p325

set_option maxRecDepth 30000 in
private theorem p2300 : Good weight ⟨31,21,7333881,7376548⟩ := move_good p2299 31

set_option maxRecDepth 30000 in
private theorem p2301 : Good weight ⟨32,22,9387566,9430233⟩ := move_good p2300 32

set_option maxRecDepth 30000 in
private theorem p2302 : Good weight ⟨33,23,11553756,11596423⟩ := move_good p2301 33

set_option maxRecDepth 30000 in
private theorem p2303 : Good weight ⟨34,24,14085311,14127978⟩ := move_good p2302 34

set_option maxRecDepth 30000 in
private theorem p2304 : Good weight ⟨35,25,17026610,17069277⟩ := move_good p2303 35

set_option maxRecDepth 30000 in
private theorem p2305 : Good weight ⟨36,26,20267428,20310095⟩ := move_good p2304 36

set_option maxRecDepth 30000 in
private theorem p2306 : Good weight ⟨37,27,23999699,24042366⟩ := move_good p2305 37

set_option maxRecDepth 30000 in
private theorem p2307 : Good weight ⟨36,26,19553026,19573138⟩ := move_good p2146 36

set_option maxRecDepth 30000 in
private theorem p2308 : Good weight ⟨39,27,24025039,24045151⟩ := move_good p2307 39

set_option maxRecDepth 30000 in
private theorem p2309 : Good weight ⟨37,27,24042368,24054088⟩ := move_good p2194 37

set_option maxRecDepth 30000 in
private theorem p2310 : Good weight ⟨36,26,19766096,19785376⟩ := move_good p2170 36

set_option maxRecDepth 30000 in
private theorem p2311 : Good weight ⟨38,27,24043703,24062983⟩ := move_good p2310 38

set_option maxRecDepth 30000 in
private theorem p2312 : Good weight ⟨37,27,24054090,24080492⟩ := move_good p2202 37

set_option maxRecDepth 30000 in
private theorem p2313 : Good weight ⟨36,26,19785378,19803952⟩ := move_good p2174 36

set_option maxRecDepth 30000 in
private theorem p2314 : Good weight ⟨38,27,24062985,24081559⟩ := move_good p2313 38

set_option maxRecDepth 30000 in
private theorem p2315 : Good weight ⟨30,20,5859255,5903514⟩ := by
  have eq : flip weight ⟨30,10,2094317,2138576⟩ = ⟨30,20,5859255,5903514⟩ := by decide +kernel
  exact eq ▸ flip_good p311

set_option maxRecDepth 30000 in
private theorem p2316 : Good weight ⟨31,21,7414676,7458935⟩ := move_good p2315 31

set_option maxRecDepth 30000 in
private theorem p2317 : Good weight ⟨32,22,9468361,9512620⟩ := move_good p2316 32

set_option maxRecDepth 30000 in
private theorem p2318 : Good weight ⟨33,23,11634551,11678810⟩ := move_good p2317 33

set_option maxRecDepth 30000 in
private theorem p2319 : Good weight ⟨34,24,14166106,14210365⟩ := move_good p2318 34

set_option maxRecDepth 30000 in
private theorem p2320 : Good weight ⟨35,25,17107405,17151664⟩ := move_good p2319 35

set_option maxRecDepth 30000 in
private theorem p2321 : Good weight ⟨36,26,20348223,20392482⟩ := move_good p2320 36

set_option maxRecDepth 30000 in
private theorem p2322 : Good weight ⟨37,27,24080494,24124753⟩ := move_good p2321 37

set_option maxRecDepth 30000 in
private theorem p2323 : Good weight ⟨38,27,24099452,28699703⟩ := move_good p2216 38

set_option maxRecDepth 30000 in
private theorem p2324 : Good weight ⟨38,27,24042368,24062983⟩ := join_good p2309 p2311

set_option maxRecDepth 30000 in
private theorem p2325 : Good weight ⟨38,27,24042368,24080492⟩ := join_good p2324 p2312

set_option maxRecDepth 30000 in
private theorem p2326 : Good weight ⟨38,27,24042368,24081559⟩ := join_good p2325 p2314

set_option maxRecDepth 30000 in
private theorem p2327 : Good weight ⟨38,27,24042368,24124753⟩ := join_good p2326 p2322

set_option maxRecDepth 30000 in
private theorem p2328 : Good weight ⟨38,27,24042368,28699703⟩ := join_good p2327 p2323

set_option maxRecDepth 30000 in
private theorem p2329 : Good weight ⟨39,27,24293858,33304116⟩ := move_good p2218 39

set_option maxRecDepth 30000 in
private theorem p2330 : Good weight ⟨39,27,23999699,24045151⟩ := join_good p2306 p2308

set_option maxRecDepth 30000 in
private theorem p2331 : Good weight ⟨39,27,23999699,28699703⟩ := join_good p2330 p2328

set_option maxRecDepth 30000 in
private theorem p2332 : Good weight ⟨39,27,23999699,33304116⟩ := join_good p2331 p2329

set_option maxRecDepth 30000 in
private theorem p2333 : Good weight ⟨40,27,25367109,38888484⟩ := move_good p2220 40

set_option maxRecDepth 30000 in
private theorem p2334 : Good weight ⟨40,27,23999699,38888484⟩ := join_good p2332 p2333

set_option maxRecDepth 30000 in
private theorem p2335 : Good weight ⟨41,27,25603045,44557233⟩ := move_good p2222 41

set_option maxRecDepth 30000 in
private theorem p2336 : Good weight ⟨41,27,23999699,44557233⟩ := join_good p2334 p2335

set_option maxRecDepth 30000 in
private theorem p2337 : Good weight ⟨42,27,26097422,50550293⟩ := move_good p2224 42

set_option maxRecDepth 30000 in
private theorem p2338 : Good weight ⟨42,27,23999699,50550293⟩ := join_good p2336 p2337

set_option maxRecDepth 30000 in
private theorem p2339 : Good weight ⟨43,27,26356175,56846944⟩ := move_good p2226 43

set_option maxRecDepth 30000 in
private theorem p2340 : Good weight ⟨43,27,23999699,56846944⟩ := join_good p2338 p2339

set_option maxRecDepth 30000 in
private theorem p2341 : Good weight ⟨44,27,28080676,64555506⟩ := move_good p2228 44

set_option maxRecDepth 30000 in
private theorem p2342 : Good weight ⟨44,27,23999699,64555506⟩ := join_good p2340 p2341

set_option maxRecDepth 30000 in
private theorem p2343 : Good weight ⟨45,27,30125901,74319000⟩ := move_good p2230 45

set_option maxRecDepth 30000 in
private theorem p2344 : Good weight ⟨45,27,23999699,74319000⟩ := join_good p2342 p2343

set_option maxRecDepth 30000 in
private theorem p2345 : Good weight ⟨46,27,30885336,84587857⟩ := move_good p2232 46

set_option maxRecDepth 30000 in
private theorem p2346 : Good weight ⟨46,27,23999699,84587857⟩ := join_good p2344 p2345

set_option maxRecDepth 30000 in
private theorem p2347 : Good weight ⟨47,27,31280422,94976910⟩ := move_good p2234 47

set_option maxRecDepth 30000 in
private theorem p2348 : Good weight ⟨47,27,23999699,94976910⟩ := join_good p2346 p2347

set_option maxRecDepth 30000 in
private theorem p2349 : Good weight ⟨48,27,32102243,105582116⟩ := move_good p2236 48

set_option maxRecDepth 30000 in
private theorem p2350 : Good weight ⟨48,27,23999699,105582116⟩ := join_good p2348 p2349

set_option maxRecDepth 30000 in
private theorem p2351 : Good weight ⟨49,27,33416881,117141358⟩ := move_good p2238 49

set_option maxRecDepth 30000 in
private theorem p2352 : Good weight ⟨49,27,23999699,117141358⟩ := join_good p2350 p2351

set_option maxRecDepth 30000 in
private theorem p2353 : Good weight ⟨50,27,33877689,129132892⟩ := move_good p2240 50

set_option maxRecDepth 30000 in
private theorem p2354 : Good weight ⟨50,27,23999699,129132892⟩ := join_good p2352 p2353

set_option maxRecDepth 30000 in
private theorem p2355 : Good weight ⟨51,27,36359870,143118445⟩ := move_good p2242 51

set_option maxRecDepth 30000 in
private theorem p2356 : Good weight ⟨51,27,23999699,143118445⟩ := join_good p2354 p2355

set_option maxRecDepth 30000 in
private theorem p2357 : Good weight ⟨52,27,37998805,158225328⟩ := move_good p2244 52

set_option maxRecDepth 30000 in
private theorem p2358 : Good weight ⟨52,27,23999699,158225328⟩ := join_good p2356 p2357

set_option maxRecDepth 30000 in
private theorem p2359 : Good weight ⟨53,27,39756639,174949228⟩ := move_good p2246 53

set_option maxRecDepth 30000 in
private theorem p2360 : Good weight ⟨53,27,23999699,174949228⟩ := join_good p2358 p2359

set_option maxRecDepth 30000 in
private theorem p2361 : Good weight ⟨54,27,41638988,192588517⟩ := move_good p2248 54

set_option maxRecDepth 30000 in
private theorem p2362 : Good weight ⟨54,27,23999699,192588517⟩ := join_good p2360 p2361

set_option maxRecDepth 30000 in
private theorem p2363 : Good weight ⟨55,27,42295097,211328599⟩ := move_good p2250 55

set_option maxRecDepth 30000 in
private theorem p2364 : Good weight ⟨55,27,23999699,211328599⟩ := join_good p2362 p2363

set_option maxRecDepth 30000 in
private theorem p2365 : Good weight ⟨56,27,44352426,230500098⟩ := move_good p2252 56

set_option maxRecDepth 30000 in
private theorem p2366 : Good weight ⟨56,27,23999699,230500098⟩ := join_good p2364 p2365

set_option maxRecDepth 30000 in
private theorem p2367 : Good weight ⟨57,27,45800343,251541360⟩ := move_good p2254 57

set_option maxRecDepth 30000 in
private theorem p2368 : Good weight ⟨57,27,23999699,251541360⟩ := join_good p2366 p2367

set_option maxRecDepth 30000 in
private theorem p2369 : Good weight ⟨58,27,46547878,272443705⟩ := move_good p2256 58

set_option maxRecDepth 30000 in
private theorem p2370 : Good weight ⟨58,27,23999699,272443705⟩ := join_good p2368 p2369

set_option maxRecDepth 30000 in
private theorem p2371 : Good weight ⟨59,27,50530390,318258163⟩ := move_good p2258 59

set_option maxRecDepth 30000 in
private theorem p2372 : Good weight ⟨59,27,23999699,318258163⟩ := join_good p2370 p2371

set_option maxRecDepth 30000 in
private theorem p2373 : Good weight ⟨60,27,56833820,351236212⟩ := move_good p2260 60

set_option maxRecDepth 30000 in
private theorem p2374 : Good weight ⟨60,27,23999699,351236212⟩ := join_good p2372 p2373

set_option maxRecDepth 30000 in
private theorem p2375 : Good weight ⟨61,27,58800811,385138448⟩ := move_good p2262 61

set_option maxRecDepth 30000 in
private theorem p2376 : Good weight ⟨61,27,23999699,385138448⟩ := join_good p2374 p2375

set_option maxRecDepth 30000 in
private theorem p2377 : Good weight ⟨62,27,59813199,418696962⟩ := move_good p2264 62

set_option maxRecDepth 30000 in
private theorem p2378 : Good weight ⟨62,27,23999699,418696962⟩ := join_good p2376 p2377

set_option maxRecDepth 30000 in
private theorem p2379 : Good weight ⟨63,27,61897008,455371266⟩ := move_good p2266 63

set_option maxRecDepth 30000 in
private theorem p2380 : Good weight ⟨63,27,23999699,455371266⟩ := join_good p2378 p2379

set_option maxRecDepth 30000 in
private theorem p2381 : Good weight ⟨64,27,69836898,498738548⟩ := move_good p2268 64

set_option maxRecDepth 30000 in
private theorem p2382 : Good weight ⟨64,27,23999699,498738548⟩ := join_good p2380 p2381

set_option maxRecDepth 30000 in
private theorem p2383 : Good weight ⟨65,27,73563169,544427533⟩ := move_good p2270 65

set_option maxRecDepth 30000 in
private theorem p2384 : Good weight ⟨65,27,23999699,544427533⟩ := join_good p2382 p2383

set_option maxRecDepth 30000 in
private theorem p2385 : Good weight ⟨66,27,80231542,597360382⟩ := move_good p2272 66

set_option maxRecDepth 30000 in
private theorem p2386 : Good weight ⟨66,27,23999699,597360382⟩ := join_good p2384 p2385

set_option maxRecDepth 30000 in
private theorem p2387 : Good weight ⟨67,27,81636360,650234724⟩ := move_good p2274 67

set_option maxRecDepth 30000 in
private theorem p2388 : Good weight ⟨67,27,23999699,650234724⟩ := join_good p2386 p2387

set_option maxRecDepth 30000 in
private theorem p2389 : Good weight ⟨68,27,84519357,703087432⟩ := move_good p2276 68

set_option maxRecDepth 30000 in
private theorem p2390 : Good weight ⟨68,27,23999699,703087432⟩ := join_good p2388 p2389

set_option maxRecDepth 30000 in
private theorem p2391 : Good weight ⟨69,27,89031479,763232714⟩ := move_good p2278 69

set_option maxRecDepth 30000 in
private theorem p2392 : Good weight ⟨69,27,23999699,763232714⟩ := join_good p2390 p2391

set_option maxRecDepth 30000 in
private theorem p2393 : Good weight ⟨70,27,95409873,825623194⟩ := move_good p2280 70

set_option maxRecDepth 30000 in
private theorem p2394 : Good weight ⟨70,27,23999699,825623194⟩ := join_good p2392 p2393

set_option maxRecDepth 30000 in
private theorem p2395 : Good weight ⟨71,27,100475506,893546609⟩ := move_good p2282 71

set_option maxRecDepth 30000 in
private theorem p2396 : Good weight ⟨71,27,23999699,893546609⟩ := join_good p2394 p2395

set_option maxRecDepth 30000 in
private theorem p2397 : Good weight ⟨72,27,105791582,963861346⟩ := move_good p2284 72

set_option maxRecDepth 30000 in
private theorem p2398 : Good weight ⟨72,27,23999699,963861346⟩ := join_good p2396 p2397

set_option maxRecDepth 30000 in
private theorem p2399 : Good weight ⟨73,27,109478773,1039249019⟩ := move_good p2286 73

set_option maxRecDepth 30000 in
private theorem p2400 : Good weight ⟨73,27,23999699,1039249019⟩ := join_good p2398 p2399

set_option maxRecDepth 30000 in
private theorem p2401 : Good weight ⟨74,27,115230366,1118453725⟩ := move_good p2288 74

set_option maxRecDepth 30000 in
private theorem p2402 : Good weight ⟨74,27,23999699,1118453725⟩ := join_good p2400 p2401

set_option maxRecDepth 30000 in
private theorem p2403 : Good weight ⟨75,27,123324332,1202682088⟩ := move_good p2290 75

set_option maxRecDepth 30000 in
private theorem p2404 : Good weight ⟨75,27,23999699,1202682088⟩ := join_good p2402 p2403

set_option maxRecDepth 30000 in
private theorem p2405 : Good weight ⟨76,27,127559185,1291338238⟩ := move_good p2292 76

set_option maxRecDepth 30000 in
private theorem p2406 : Good weight ⟨76,27,23999699,1291338238⟩ := join_good p2404 p2405

set_option maxRecDepth 30000 in
private theorem p2407 : Good weight ⟨77,27,136417399,1383302435⟩ := move_good p2294 77

set_option maxRecDepth 30000 in
private theorem p2408 : Good weight ⟨77,27,23999699,1383302435⟩ := join_good p2406 p2407

set_option maxRecDepth 30000 in
private theorem p2409 : Good weight ⟨78,27,148245448,1488430350⟩ := move_good p2296 78

set_option maxRecDepth 30000 in
private theorem p2410 : Good weight ⟨78,27,23999699,1488430350⟩ := join_good p2408 p2409

set_option maxRecDepth 30000 in
private theorem p2411 : Good weight ⟨36,26,19722991,19758363⟩ := move_good p2165 36

set_option maxRecDepth 30000 in
private theorem p2412 : Good weight ⟨37,27,23455262,23490634⟩ := move_good p2411 37

set_option maxRecDepth 30000 in
private theorem p2413 : Good weight ⟨38,28,27732869,27768241⟩ := move_good p2412 38

set_option maxRecDepth 30000 in
private theorem p2414 : Good weight ⟨37,27,23285297,23305409⟩ := move_good p2307 37

set_option maxRecDepth 30000 in
private theorem p2415 : Good weight ⟨39,28,27757310,27777422⟩ := move_good p2414 39

set_option maxRecDepth 30000 in
private theorem p2416 : Good weight ⟨37,27,23498367,23517647⟩ := move_good p2310 37

set_option maxRecDepth 30000 in
private theorem p2417 : Good weight ⟨38,28,27775974,27795254⟩ := move_good p2416 38

set_option maxRecDepth 30000 in
private theorem p2418 : Good weight ⟨36,26,19573140,19609562⟩ := move_good p2154 36

set_option maxRecDepth 30000 in
private theorem p2419 : Good weight ⟨37,27,23305411,23341833⟩ := move_good p2418 37

set_option maxRecDepth 30000 in
private theorem p2420 : Good weight ⟨39,28,27777424,27813846⟩ := move_good p2419 39

set_option maxRecDepth 30000 in
private theorem p2421 : Good weight ⟨36,26,19803954,19820735⟩ := move_good p2176 36

set_option maxRecDepth 30000 in
private theorem p2422 : Good weight ⟨37,27,23536225,23553006⟩ := move_good p2421 37

set_option maxRecDepth 30000 in
private theorem p2423 : Good weight ⟨38,28,27813832,27830613⟩ := move_good p2422 38

set_option maxRecDepth 30000 in
private theorem p2424 : Good weight ⟨36,26,19611188,19691284⟩ := move_good p2159 36

set_option maxRecDepth 30000 in
private theorem p2425 : Good weight ⟨37,27,23343459,23423555⟩ := move_good p2424 37

set_option maxRecDepth 30000 in
private theorem p2426 : Good weight ⟨39,28,27815472,27895568⟩ := move_good p2425 39

set_option maxRecDepth 30000 in
private theorem p2427 : Good weight ⟨37,27,23584040,23733954⟩ := move_good p2139 37

set_option maxRecDepth 30000 in
private theorem p2428 : Good weight ⟨38,28,27861647,28011561⟩ := move_good p2427 38

set_option maxRecDepth 30000 in
private theorem p2429 : Good weight ⟨39,28,28008238,28025019⟩ := move_good p2422 39

set_option maxRecDepth 30000 in
private theorem p2430 : Good weight ⟨37,27,23737294,23776789⟩ := move_good p2144 37

set_option maxRecDepth 30000 in
private theorem p2431 : Good weight ⟨38,28,28014901,28054396⟩ := move_good p2430 38

set_option maxRecDepth 30000 in
private theorem p2432 : Good weight ⟨37,27,23554116,23584038⟩ := move_good p2135 37

set_option maxRecDepth 30000 in
private theorem p2433 : Good weight ⟨39,28,28026129,28056051⟩ := move_good p2432 39

set_option maxRecDepth 30000 in
private theorem p2434 : Good weight ⟨37,27,23776791,23816764⟩ := move_good p2152 37

set_option maxRecDepth 30000 in
private theorem p2435 : Good weight ⟨38,28,28054398,28094371⟩ := move_good p2434 38

set_option maxRecDepth 30000 in
private theorem p2436 : Good weight ⟨34,24,13251013,13274386⟩ := move_good p1919 34

set_option maxRecDepth 30000 in
private theorem p2437 : Good weight ⟨35,25,16192312,16215685⟩ := move_good p2436 35

set_option maxRecDepth 30000 in
private theorem p2438 : Good weight ⟨36,26,19433130,19456503⟩ := move_good p2437 36

set_option maxRecDepth 30000 in
private theorem p2439 : Good weight ⟨38,27,23710737,23734110⟩ := move_good p2438 38

set_option maxRecDepth 30000 in
private theorem p2440 : Good weight ⟨38,27,23584040,23734110⟩ := join_good p2427 p2439

set_option maxRecDepth 30000 in
private theorem p2441 : Good weight ⟨39,28,28056053,28206123⟩ := move_good p2440 39

set_option maxRecDepth 30000 in
private theorem p2442 : Good weight ⟨34,24,13971430,14035466⟩ := move_good p1800 34

set_option maxRecDepth 30000 in
private theorem p2443 : Good weight ⟨35,25,16912729,16976765⟩ := move_good p2442 35

set_option maxRecDepth 30000 in
private theorem p2444 : Good weight ⟨36,26,20153547,20217583⟩ := move_good p2443 36

set_option maxRecDepth 30000 in
private theorem p2445 : Good weight ⟨37,27,23885818,23949854⟩ := move_good p2444 37

set_option maxRecDepth 30000 in
private theorem p2446 : Good weight ⟨38,28,28163425,28227461⟩ := move_good p2445 38

set_option maxRecDepth 30000 in
private theorem p2447 : Good weight ⟨35,25,16215687,16227853⟩ := move_good p2168 35

set_option maxRecDepth 30000 in
private theorem p2448 : Good weight ⟨36,26,19456505,19468671⟩ := move_good p2447 36

set_option maxRecDepth 30000 in
private theorem p2449 : Good weight ⟨38,27,23734112,23746278⟩ := move_good p2448 38

set_option maxRecDepth 30000 in
private theorem p2450 : Good weight ⟨36,26,19488159,19521073⟩ := move_good p2142 36

set_option maxRecDepth 30000 in
private theorem p2451 : Good weight ⟨38,27,23765766,23798680⟩ := move_good p2450 38

set_option maxRecDepth 30000 in
private theorem p2452 : Good weight ⟨38,27,23734112,23776789⟩ := join_good p2449 p2430

set_option maxRecDepth 30000 in
private theorem p2453 : Good weight ⟨38,27,23734112,23798680⟩ := join_good p2452 p2451

set_option maxRecDepth 30000 in
private theorem p2454 : Good weight ⟨38,27,23734112,23816764⟩ := join_good p2453 p2434

set_option maxRecDepth 30000 in
private theorem p2455 : Good weight ⟨39,28,28206125,28288777⟩ := move_good p2454 39

set_option maxRecDepth 30000 in
private theorem p2456 : Good weight ⟨38,28,28277306,28319973⟩ := move_good p2306 38

set_option maxRecDepth 30000 in
private theorem p2457 : Good weight ⟨37,27,23816766,23847831⟩ := move_good p2157 37

set_option maxRecDepth 30000 in
private theorem p2458 : Good weight ⟨38,27,23830633,23850745⟩ := move_good p2307 38

set_option maxRecDepth 30000 in
private theorem p2459 : Good weight ⟨30,20,5626594,5648721⟩ := by
  have eq : flip weight ⟨30,10,2349110,2371237⟩ = ⟨30,20,5626594,5648721⟩ := by decide +kernel
  exact eq ▸ flip_good p346

set_option maxRecDepth 30000 in
private theorem p2460 : Good weight ⟨31,21,7182015,7204142⟩ := move_good p2459 31

set_option maxRecDepth 30000 in
private theorem p2461 : Good weight ⟨32,22,9235700,9257827⟩ := move_good p2460 32

set_option maxRecDepth 30000 in
private theorem p2462 : Good weight ⟨33,23,11401890,11424017⟩ := move_good p2461 33

set_option maxRecDepth 30000 in
private theorem p2463 : Good weight ⟨34,24,13933445,13955572⟩ := move_good p2462 34

set_option maxRecDepth 30000 in
private theorem p2464 : Good weight ⟨35,25,16874744,16896871⟩ := move_good p2463 35

set_option maxRecDepth 30000 in
private theorem p2465 : Good weight ⟨36,26,20115562,20137689⟩ := move_good p2464 36

set_option maxRecDepth 30000 in
private theorem p2466 : Good weight ⟨37,27,23847833,23869960⟩ := move_good p2465 37

set_option maxRecDepth 30000 in
private theorem p2467 : Good weight ⟨38,27,23850747,23887169⟩ := move_good p2418 38

set_option maxRecDepth 30000 in
private theorem p2468 : Good weight ⟨33,23,10481636,10494271⟩ := move_good p1924 33

set_option maxRecDepth 30000 in
private theorem p2469 : Good weight ⟨34,24,13013191,13025826⟩ := move_good p2468 34

set_option maxRecDepth 30000 in
private theorem p2470 : Good weight ⟨35,25,15954490,15967125⟩ := move_good p2469 35

set_option maxRecDepth 30000 in
private theorem p2471 : Good weight ⟨37,26,19686761,19699396⟩ := move_good p2470 37

set_option maxRecDepth 30000 in
private theorem p2472 : Good weight ⟨37,26,19611188,19699396⟩ := join_good p2424 p2471

set_option maxRecDepth 30000 in
private theorem p2473 : Good weight ⟨38,27,23888795,23977003⟩ := move_good p2472 38

set_option maxRecDepth 30000 in
private theorem p2474 : Good weight ⟨30,20,5749096,5778458⟩ := by
  have eq : flip weight ⟨30,10,2219373,2248735⟩ = ⟨30,20,5749096,5778458⟩ := by decide +kernel
  exact eq ▸ flip_good p339

set_option maxRecDepth 30000 in
private theorem p2475 : Good weight ⟨31,21,7304517,7333879⟩ := move_good p2474 31

set_option maxRecDepth 30000 in
private theorem p2476 : Good weight ⟨32,22,9358202,9387564⟩ := move_good p2475 32

set_option maxRecDepth 30000 in
private theorem p2477 : Good weight ⟨33,23,11524392,11553754⟩ := move_good p2476 33

set_option maxRecDepth 30000 in
private theorem p2478 : Good weight ⟨34,24,14055947,14085309⟩ := move_good p2477 34

set_option maxRecDepth 30000 in
private theorem p2479 : Good weight ⟨35,25,16997246,17026608⟩ := move_good p2478 35

set_option maxRecDepth 30000 in
private theorem p2480 : Good weight ⟨36,26,20238064,20267426⟩ := move_good p2479 36

set_option maxRecDepth 30000 in
private theorem p2481 : Good weight ⟨37,27,23970335,23999697⟩ := move_good p2480 37

set_option maxRecDepth 30000 in
private theorem p2482 : Good weight ⟨38,27,23816766,23850745⟩ := join_good p2457 p2458

set_option maxRecDepth 30000 in
private theorem p2483 : Good weight ⟨38,27,23816766,23869960⟩ := join_good p2482 p2466

set_option maxRecDepth 30000 in
private theorem p2484 : Good weight ⟨38,27,23816766,23887169⟩ := join_good p2483 p2467

set_option maxRecDepth 30000 in
private theorem p2485 : Good weight ⟨38,27,23816766,23949854⟩ := join_good p2484 p2445

set_option maxRecDepth 30000 in
private theorem p2486 : Good weight ⟨38,27,23816766,23977003⟩ := join_good p2485 p2473

set_option maxRecDepth 30000 in
private theorem p2487 : Good weight ⟨38,27,23816766,23999697⟩ := join_good p2486 p2481

set_option maxRecDepth 30000 in
private theorem p2488 : Good weight ⟨39,28,28288779,28471710⟩ := move_good p2487 39

set_option maxRecDepth 30000 in
private theorem p2489 : Good weight ⟨30,20,5945786,5977167⟩ := by
  have eq : flip weight ⟨30,10,2020664,2052045⟩ = ⟨30,20,5945786,5977167⟩ := by decide +kernel
  exact eq ▸ flip_good p337

set_option maxRecDepth 30000 in
private theorem p2490 : Good weight ⟨31,21,7501207,7532588⟩ := move_good p2489 31

set_option maxRecDepth 30000 in
private theorem p2491 : Good weight ⟨32,22,9554892,9586273⟩ := move_good p2490 32

set_option maxRecDepth 30000 in
private theorem p2492 : Good weight ⟨33,23,11721082,11752463⟩ := move_good p2491 33

set_option maxRecDepth 30000 in
private theorem p2493 : Good weight ⟨34,24,14252637,14284018⟩ := move_good p2492 34

set_option maxRecDepth 30000 in
private theorem p2494 : Good weight ⟨35,25,17193936,17225317⟩ := move_good p2493 35

set_option maxRecDepth 30000 in
private theorem p2495 : Good weight ⟨36,26,20434754,20466135⟩ := move_good p2494 36

set_option maxRecDepth 30000 in
private theorem p2496 : Good weight ⟨37,27,24167025,24198406⟩ := move_good p2495 37

set_option maxRecDepth 30000 in
private theorem p2497 : Good weight ⟨38,28,28444632,28476013⟩ := move_good p2496 38

set_option maxRecDepth 30000 in
private theorem p2498 : Good weight ⟨39,28,28471712,28514379⟩ := move_good p2306 39

set_option maxRecDepth 30000 in
private theorem p2499 : Good weight ⟨30,20,5977169,6030310⟩ := by
  have eq : flip weight ⟨30,10,1967521,2020662⟩ = ⟨30,20,5977169,6030310⟩ := by decide +kernel
  exact eq ▸ flip_good p335

set_option maxRecDepth 30000 in
private theorem p2500 : Good weight ⟨31,21,7532590,7585731⟩ := move_good p2499 31

set_option maxRecDepth 30000 in
private theorem p2501 : Good weight ⟨32,22,9586275,9639416⟩ := move_good p2500 32

set_option maxRecDepth 30000 in
private theorem p2502 : Good weight ⟨33,23,11752465,11805606⟩ := move_good p2501 33

set_option maxRecDepth 30000 in
private theorem p2503 : Good weight ⟨34,24,14284020,14337161⟩ := move_good p2502 34

set_option maxRecDepth 30000 in
private theorem p2504 : Good weight ⟨35,25,17225319,17278460⟩ := move_good p2503 35

set_option maxRecDepth 30000 in
private theorem p2505 : Good weight ⟨36,26,20466137,20519278⟩ := move_good p2504 36

set_option maxRecDepth 30000 in
private theorem p2506 : Good weight ⟨37,27,24198408,24251549⟩ := move_good p2505 37

set_option maxRecDepth 30000 in
private theorem p2507 : Good weight ⟨38,28,28476015,28529156⟩ := move_good p2506 38

set_option maxRecDepth 30000 in
private theorem p2508 : Good weight ⟨39,28,28514381,33171716⟩ := move_good p2328 39

set_option maxRecDepth 30000 in
private theorem p2509 : Good weight ⟨39,28,27732869,27777422⟩ := join_good p2413 p2415

set_option maxRecDepth 30000 in
private theorem p2510 : Good weight ⟨39,28,27732869,27795254⟩ := join_good p2509 p2417

set_option maxRecDepth 30000 in
private theorem p2511 : Good weight ⟨39,28,27732869,27813846⟩ := join_good p2510 p2420

set_option maxRecDepth 30000 in
private theorem p2512 : Good weight ⟨39,28,27732869,27830613⟩ := join_good p2511 p2423

set_option maxRecDepth 30000 in
private theorem p2513 : Good weight ⟨39,28,27732869,27895568⟩ := join_good p2512 p2426

set_option maxRecDepth 30000 in
private theorem p2514 : Good weight ⟨39,28,27732869,28011561⟩ := join_good p2513 p2428

set_option maxRecDepth 30000 in
private theorem p2515 : Good weight ⟨39,28,27732869,28025019⟩ := join_good p2514 p2429

set_option maxRecDepth 30000 in
private theorem p2516 : Good weight ⟨39,28,27732869,28054396⟩ := join_good p2515 p2431

set_option maxRecDepth 30000 in
private theorem p2517 : Good weight ⟨39,28,27732869,28056051⟩ := join_good p2516 p2433

set_option maxRecDepth 30000 in
private theorem p2518 : Good weight ⟨39,28,27732869,28094371⟩ := join_good p2517 p2435

set_option maxRecDepth 30000 in
private theorem p2519 : Good weight ⟨39,28,27732869,28206123⟩ := join_good p2518 p2441

set_option maxRecDepth 30000 in
private theorem p2520 : Good weight ⟨39,28,27732869,28227461⟩ := join_good p2519 p2446

set_option maxRecDepth 30000 in
private theorem p2521 : Good weight ⟨39,28,27732869,28288777⟩ := join_good p2520 p2455

set_option maxRecDepth 30000 in
private theorem p2522 : Good weight ⟨39,28,27732869,28319973⟩ := join_good p2521 p2456

set_option maxRecDepth 30000 in
private theorem p2523 : Good weight ⟨39,28,27732869,28471710⟩ := join_good p2522 p2488

set_option maxRecDepth 30000 in
private theorem p2524 : Good weight ⟨39,28,27732869,28476013⟩ := join_good p2523 p2497

set_option maxRecDepth 30000 in
private theorem p2525 : Good weight ⟨39,28,27732869,28514379⟩ := join_good p2524 p2498

set_option maxRecDepth 30000 in
private theorem p2526 : Good weight ⟨39,28,27732869,28529156⟩ := join_good p2525 p2507

set_option maxRecDepth 30000 in
private theorem p2527 : Good weight ⟨39,28,27732869,33171716⟩ := join_good p2526 p2508

set_option maxRecDepth 30000 in
private theorem p2528 : Good weight ⟨40,28,29544963,38849380⟩ := move_good p2332 40

set_option maxRecDepth 30000 in
private theorem p2529 : Good weight ⟨40,28,27732869,38849380⟩ := join_good p2527 p2528

set_option maxRecDepth 30000 in
private theorem p2530 : Good weight ⟨41,28,29780899,44669684⟩ := move_good p2334 41

set_option maxRecDepth 30000 in
private theorem p2531 : Good weight ⟨41,28,27732869,44669684⟩ := join_good p2529 p2530

set_option maxRecDepth 30000 in
private theorem p2532 : Good weight ⟨42,28,30275276,50832810⟩ := move_good p2336 42

set_option maxRecDepth 30000 in
private theorem p2533 : Good weight ⟨42,28,27732869,50832810⟩ := join_good p2531 p2532

set_option maxRecDepth 30000 in
private theorem p2534 : Good weight ⟨43,28,30534029,57084623⟩ := move_good p2338 43

set_option maxRecDepth 30000 in
private theorem p2535 : Good weight ⟨43,28,27732869,57084623⟩ := join_good p2533 p2534

set_option maxRecDepth 30000 in
private theorem p2536 : Good weight ⟨44,28,32258530,65105775⟩ := move_good p2340 44

set_option maxRecDepth 30000 in
private theorem p2537 : Good weight ⟨44,28,27732869,65105775⟩ := join_good p2535 p2536

set_option maxRecDepth 30000 in
private theorem p2538 : Good weight ⟨45,28,34303755,74859562⟩ := move_good p2342 45

set_option maxRecDepth 30000 in
private theorem p2539 : Good weight ⟨45,28,27732869,74859562⟩ := join_good p2537 p2538

set_option maxRecDepth 30000 in
private theorem p2540 : Good weight ⟨46,28,35063190,85382491⟩ := move_good p2344 46

set_option maxRecDepth 30000 in
private theorem p2541 : Good weight ⟨46,28,27732869,85382491⟩ := join_good p2539 p2540

set_option maxRecDepth 30000 in
private theorem p2542 : Good weight ⟨47,28,35458276,96046434⟩ := move_good p2346 47

set_option maxRecDepth 30000 in
private theorem p2543 : Good weight ⟨47,28,27732869,96046434⟩ := join_good p2541 p2542

set_option maxRecDepth 30000 in
private theorem p2544 : Good weight ⟨48,28,36280097,107257308⟩ := move_good p2348 48

set_option maxRecDepth 30000 in
private theorem p2545 : Good weight ⟨48,28,27732869,107257308⟩ := join_good p2543 p2544

set_option maxRecDepth 30000 in
private theorem p2546 : Good weight ⟨49,28,37594735,119177152⟩ := move_good p2350 49

set_option maxRecDepth 30000 in
private theorem p2547 : Good weight ⟨49,28,27732869,119177152⟩ := join_good p2545 p2546

set_option maxRecDepth 30000 in
private theorem p2548 : Good weight ⟨50,28,38055543,131197202⟩ := move_good p2352 50

set_option maxRecDepth 30000 in
private theorem p2549 : Good weight ⟨50,28,27732869,131197202⟩ := join_good p2547 p2548

set_option maxRecDepth 30000 in
private theorem p2550 : Good weight ⟨51,28,40537724,145670917⟩ := move_good p2354 51

set_option maxRecDepth 30000 in
private theorem p2551 : Good weight ⟨51,28,27732869,145670917⟩ := join_good p2549 p2550

set_option maxRecDepth 30000 in
private theorem p2552 : Good weight ⟨52,28,42176659,161295405⟩ := move_good p2356 52

set_option maxRecDepth 30000 in
private theorem p2553 : Good weight ⟨52,28,27732869,161295405⟩ := join_good p2551 p2552

set_option maxRecDepth 30000 in
private theorem p2554 : Good weight ⟨53,28,43934493,178160122⟩ := move_good p2358 53

set_option maxRecDepth 30000 in
private theorem p2555 : Good weight ⟨53,28,27732869,178160122⟩ := join_good p2553 p2554

set_option maxRecDepth 30000 in
private theorem p2556 : Good weight ⟨54,28,45816842,196766371⟩ := move_good p2360 54

set_option maxRecDepth 30000 in
private theorem p2557 : Good weight ⟨54,28,27732869,196766371⟩ := join_good p2555 p2556

set_option maxRecDepth 30000 in
private theorem p2558 : Good weight ⟨55,28,46472951,215061769⟩ := move_good p2362 55

set_option maxRecDepth 30000 in
private theorem p2559 : Good weight ⟨55,28,27732869,215061769⟩ := join_good p2557 p2558

set_option maxRecDepth 30000 in
private theorem p2560 : Good weight ⟨56,28,48530280,235859180⟩ := move_good p2364 56

set_option maxRecDepth 30000 in
private theorem p2561 : Good weight ⟨56,28,27732869,235859180⟩ := join_good p2559 p2560

set_option maxRecDepth 30000 in
private theorem p2562 : Good weight ⟨57,28,49978197,256478596⟩ := move_good p2366 57

set_option maxRecDepth 30000 in
private theorem p2563 : Good weight ⟨57,28,27732869,256478596⟩ := join_good p2561 p2562

set_option maxRecDepth 30000 in
private theorem p2564 : Good weight ⟨58,28,50725732,278267393⟩ := move_good p2368 58

set_option maxRecDepth 30000 in
private theorem p2565 : Good weight ⟨58,28,27732869,278267393⟩ := join_good p2563 p2564

set_option maxRecDepth 30000 in
private theorem p2566 : Good weight ⟨59,28,54708244,303152250⟩ := move_good p2370 59

set_option maxRecDepth 30000 in
private theorem p2567 : Good weight ⟨59,28,27732869,303152250⟩ := join_good p2565 p2566

set_option maxRecDepth 30000 in
private theorem p2568 : Good weight ⟨60,28,61011674,355270138⟩ := move_good p2372 60

set_option maxRecDepth 30000 in
private theorem p2569 : Good weight ⟨60,28,27732869,355270138⟩ := join_good p2567 p2568

set_option maxRecDepth 30000 in
private theorem p2570 : Good weight ⟨61,28,62978665,390215178⟩ := move_good p2374 61

set_option maxRecDepth 30000 in
private theorem p2571 : Good weight ⟨61,28,27732869,390215178⟩ := join_good p2569 p2570

set_option maxRecDepth 30000 in
private theorem p2572 : Good weight ⟨62,28,63991053,425129802⟩ := move_good p2376 62

set_option maxRecDepth 30000 in
private theorem p2573 : Good weight ⟨62,28,27732869,425129802⟩ := join_good p2571 p2572

set_option maxRecDepth 30000 in
private theorem p2574 : Good weight ⟨63,28,66074862,460772125⟩ := move_good p2378 63

set_option maxRecDepth 30000 in
private theorem p2575 : Good weight ⟨63,28,27732869,460772125⟩ := join_good p2573 p2574

set_option maxRecDepth 30000 in
private theorem p2576 : Good weight ⟨64,28,74014752,505386319⟩ := move_good p2380 64

set_option maxRecDepth 30000 in
private theorem p2577 : Good weight ⟨64,28,27732869,505386319⟩ := join_good p2575 p2576

set_option maxRecDepth 30000 in
private theorem p2578 : Good weight ⟨65,28,77741023,552479872⟩ := move_good p2382 65

set_option maxRecDepth 30000 in
private theorem p2579 : Good weight ⟨65,28,27732869,552479872⟩ := join_good p2577 p2578

set_option maxRecDepth 30000 in
private theorem p2580 : Good weight ⟨66,28,84409396,604837230⟩ := move_good p2384 66

set_option maxRecDepth 30000 in
private theorem p2581 : Good weight ⟨66,28,27732869,604837230⟩ := join_good p2579 p2580

set_option maxRecDepth 30000 in
private theorem p2582 : Good weight ⟨67,28,85814214,659174897⟩ := move_good p2386 67

set_option maxRecDepth 30000 in
private theorem p2583 : Good weight ⟨67,28,27732869,659174897⟩ := join_good p2581 p2582

set_option maxRecDepth 30000 in
private theorem p2584 : Good weight ⟨68,28,88697211,714932236⟩ := move_good p2388 68

set_option maxRecDepth 30000 in
private theorem p2585 : Good weight ⟨68,28,27732869,714932236⟩ := join_good p2583 p2584

set_option maxRecDepth 30000 in
private theorem p2586 : Good weight ⟨69,28,93209333,772297066⟩ := move_good p2390 69

set_option maxRecDepth 30000 in
private theorem p2587 : Good weight ⟨69,28,27732869,772297066⟩ := join_good p2585 p2586

set_option maxRecDepth 30000 in
private theorem p2588 : Good weight ⟨70,28,99587727,838820742⟩ := move_good p2392 70

set_option maxRecDepth 30000 in
private theorem p2589 : Good weight ⟨70,28,27732869,838820742⟩ := join_good p2587 p2588

set_option maxRecDepth 30000 in
private theorem p2590 : Good weight ⟨71,28,104653360,906276855⟩ := move_good p2394 71

set_option maxRecDepth 30000 in
private theorem p2591 : Good weight ⟨71,28,27732869,906276855⟩ := join_good p2589 p2590

set_option maxRecDepth 30000 in
private theorem p2592 : Good weight ⟨72,28,109969436,979516346⟩ := move_good p2396 72

set_option maxRecDepth 30000 in
private theorem p2593 : Good weight ⟨72,28,27732869,979516346⟩ := join_good p2591 p2592

set_option maxRecDepth 30000 in
private theorem p2594 : Good weight ⟨73,28,113656627,1053518274⟩ := move_good p2398 73

set_option maxRecDepth 30000 in
private theorem p2595 : Good weight ⟨73,28,27732869,1053518274⟩ := join_good p2593 p2594

set_option maxRecDepth 30000 in
private theorem p2596 : Good weight ⟨74,28,119408220,1134657540⟩ := move_good p2400 74

set_option maxRecDepth 30000 in
private theorem p2597 : Good weight ⟨74,28,27732869,1134657540⟩ := join_good p2595 p2596

set_option maxRecDepth 30000 in
private theorem p2598 : Good weight ⟨75,28,127502186,1221956212⟩ := move_good p2402 75

set_option maxRecDepth 30000 in
private theorem p2599 : Good weight ⟨75,28,27732869,1221956212⟩ := join_good p2597 p2598

set_option maxRecDepth 30000 in
private theorem p2600 : Good weight ⟨76,28,131737039,1310419428⟩ := move_good p2404 76

set_option maxRecDepth 30000 in
private theorem p2601 : Good weight ⟨76,28,27732869,1310419428⟩ := join_good p2599 p2600

set_option maxRecDepth 30000 in
private theorem p2602 : Good weight ⟨77,28,140595253,1407933792⟩ := move_good p2406 77

set_option maxRecDepth 30000 in
private theorem p2603 : Good weight ⟨77,28,27732869,1407933792⟩ := join_good p2601 p2602

set_option maxRecDepth 30000 in
private theorem p2604 : Good weight ⟨78,28,152423302,1511726038⟩ := move_good p2408 78

set_option maxRecDepth 30000 in
private theorem p2605 : Good weight ⟨78,28,27732869,1511726038⟩ := join_good p2603 p2604

set_option maxRecDepth 30000 in
private theorem p2606 : Good weight ⟨30,9,2724137,2724994⟩ := FourthSuffixBank.Cert.stage30 (9,2724137,2724994) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p2607 : Good weight ⟨30,21,5272837,5273694⟩ := by
  have eq : flip weight ⟨30,9,2724137,2724994⟩ = ⟨30,21,5272837,5273694⟩ := by decide +kernel
  exact eq ▸ flip_good p2606

set_option maxRecDepth 30000 in
private theorem p2608 : Good weight ⟨31,22,6828258,6829115⟩ := move_good p2607 31

set_option maxRecDepth 30000 in
private theorem p2609 : Good weight ⟨32,23,8881943,8882800⟩ := move_good p2608 32

set_option maxRecDepth 30000 in
private theorem p2610 : Good weight ⟨35,24,11823242,11824099⟩ := move_good p2609 35

set_option maxRecDepth 30000 in
private theorem p2611 : Good weight ⟨36,25,15064060,15064917⟩ := move_good p2610 36

set_option maxRecDepth 30000 in
private theorem p2612 : Good weight ⟨37,26,18796331,18797188⟩ := move_good p2611 37

set_option maxRecDepth 30000 in
private theorem p2613 : Good weight ⟨38,27,23073938,23074795⟩ := move_good p2612 38

set_option maxRecDepth 30000 in
private theorem p2614 : Good weight ⟨36,26,19342403,19365355⟩ := move_good p2137 36

set_option maxRecDepth 30000 in
private theorem p2615 : Good weight ⟨37,27,23074674,23097626⟩ := move_good p2614 37

set_option maxRecDepth 30000 in
private theorem p2616 : Good weight ⟨38,27,23073938,23097626⟩ := join_good p2613 p2615

set_option maxRecDepth 30000 in
private theorem p2617 : Good weight ⟨39,28,27545951,27569639⟩ := move_good p2616 39

set_option maxRecDepth 30000 in
private theorem p2618 : Good weight ⟨38,28,27562904,27583016⟩ := move_good p2414 38

set_option maxRecDepth 30000 in
private theorem p2619 : Good weight ⟨34,24,13183240,13201412⟩ := move_good p1908 34

set_option maxRecDepth 30000 in
private theorem p2620 : Good weight ⟨35,25,16124539,16142711⟩ := move_good p2619 35

set_option maxRecDepth 30000 in
private theorem p2621 : Good weight ⟨36,26,19365357,19383529⟩ := move_good p2620 36

set_option maxRecDepth 30000 in
private theorem p2622 : Good weight ⟨37,27,23097628,23115800⟩ := move_good p2621 37

set_option maxRecDepth 30000 in
private theorem p2623 : Good weight ⟨39,28,27569641,27587813⟩ := move_good p2622 39

set_option maxRecDepth 30000 in
private theorem p2624 : Good weight ⟨38,28,27583018,27619440⟩ := move_good p2419 38

set_option maxRecDepth 30000 in
private theorem p2625 : Good weight ⟨35,25,16167839,16191985⟩ := move_good p2163 35

set_option maxRecDepth 30000 in
private theorem p2626 : Good weight ⟨36,26,19408657,19432803⟩ := move_good p2625 36

set_option maxRecDepth 30000 in
private theorem p2627 : Good weight ⟨37,27,23140928,23165074⟩ := move_good p2626 37

set_option maxRecDepth 30000 in
private theorem p2628 : Good weight ⟨39,28,27612941,27637087⟩ := move_good p2627 39

set_option maxRecDepth 30000 in
private theorem p2629 : Good weight ⟨38,28,27621066,27701162⟩ := move_good p2425 38

set_option maxRecDepth 30000 in
private theorem p2630 : Good weight ⟨37,27,23220430,23253344⟩ := move_good p2450 37

set_option maxRecDepth 30000 in
private theorem p2631 : Good weight ⟨39,28,27692443,27725357⟩ := move_good p2630 39

set_option maxRecDepth 30000 in
private theorem p2632 : Good weight ⟨39,28,27545951,27583016⟩ := join_good p2617 p2618

set_option maxRecDepth 30000 in
private theorem p2633 : Good weight ⟨39,28,27545951,27587813⟩ := join_good p2632 p2623

set_option maxRecDepth 30000 in
private theorem p2634 : Good weight ⟨39,28,27545951,27619440⟩ := join_good p2633 p2624

set_option maxRecDepth 30000 in
private theorem p2635 : Good weight ⟨39,28,27545951,27637087⟩ := join_good p2634 p2628

set_option maxRecDepth 30000 in
private theorem p2636 : Good weight ⟨39,28,27545951,27701162⟩ := join_good p2635 p2629

set_option maxRecDepth 30000 in
private theorem p2637 : Good weight ⟨39,28,27545951,27725357⟩ := join_good p2636 p2631

set_option maxRecDepth 30000 in
private theorem p2638 : Good weight ⟨40,29,33091215,33270621⟩ := move_good p2637 40

set_option maxRecDepth 30000 in
private theorem p2639 : Good weight ⟨30,20,6293689,6306401⟩ := by
  have eq : flip weight ⟨30,10,1691430,1704142⟩ = ⟨30,20,6293689,6306401⟩ := by decide +kernel
  exact eq ▸ flip_good p406

set_option maxRecDepth 30000 in
private theorem p2640 : Good weight ⟨31,21,7849110,7861822⟩ := move_good p2639 31

set_option maxRecDepth 30000 in
private theorem p2641 : Good weight ⟨32,22,9902795,9915507⟩ := move_good p2640 32

set_option maxRecDepth 30000 in
private theorem p2642 : Good weight ⟨33,23,12068985,12081697⟩ := move_good p2641 33

set_option maxRecDepth 30000 in
private theorem p2643 : Good weight ⟨34,24,14600540,14613252⟩ := move_good p2642 34

set_option maxRecDepth 30000 in
private theorem p2644 : Good weight ⟨35,25,17541839,17554551⟩ := move_good p2643 35

set_option maxRecDepth 30000 in
private theorem p2645 : Good weight ⟨36,26,20782657,20795369⟩ := move_good p2644 36

set_option maxRecDepth 30000 in
private theorem p2646 : Good weight ⟨37,27,24514928,24527640⟩ := move_good p2645 37

set_option maxRecDepth 30000 in
private theorem p2647 : Good weight ⟨38,28,28792535,28805247⟩ := move_good p2646 38

set_option maxRecDepth 30000 in
private theorem p2648 : Good weight ⟨39,29,33264548,33277260⟩ := move_good p2647 39

set_option maxRecDepth 30000 in
private theorem p2649 : Good weight ⟨40,29,33091215,33277260⟩ := join_good p2638 p2648

set_option maxRecDepth 30000 in
private theorem p2650 : Good weight ⟨35,25,16227855,16247339⟩ := move_good p2172 35

set_option maxRecDepth 30000 in
private theorem p2651 : Good weight ⟨36,26,19468673,19488157⟩ := move_good p2650 36

set_option maxRecDepth 30000 in
private theorem p2652 : Good weight ⟨37,27,23200944,23220428⟩ := move_good p2651 37

set_option maxRecDepth 30000 in
private theorem p2653 : Good weight ⟨38,28,27478551,27498035⟩ := move_good p2652 38

set_option maxRecDepth 30000 in
private theorem p2654 : Good weight ⟨41,29,33259751,33279235⟩ := move_good p2653 41

set_option maxRecDepth 30000 in
private theorem p2655 : Good weight ⟨40,29,33278133,38716980⟩ := move_good p2527 40

set_option maxRecDepth 30000 in
private theorem p2656 : Good weight ⟨41,29,33514069,44630580⟩ := move_good p2529 41

set_option maxRecDepth 30000 in
private theorem p2657 : Good weight ⟨41,29,33091215,33279235⟩ := join_good p2649 p2654

set_option maxRecDepth 30000 in
private theorem p2658 : Good weight ⟨41,29,33091215,38716980⟩ := join_good p2657 p2655

set_option maxRecDepth 30000 in
private theorem p2659 : Good weight ⟨41,29,33091215,44630580⟩ := join_good p2658 p2656

set_option maxRecDepth 30000 in
private theorem p2660 : Good weight ⟨42,29,34008446,50945261⟩ := move_good p2531 42

set_option maxRecDepth 30000 in
private theorem p2661 : Good weight ⟨42,29,33091215,50945261⟩ := join_good p2659 p2660

set_option maxRecDepth 30000 in
private theorem p2662 : Good weight ⟨43,29,34267199,57367140⟩ := move_good p2533 43

set_option maxRecDepth 30000 in
private theorem p2663 : Good weight ⟨43,29,33091215,57367140⟩ := join_good p2661 p2662

set_option maxRecDepth 30000 in
private theorem p2664 : Good weight ⟨44,29,35991700,65343454⟩ := move_good p2535 44

set_option maxRecDepth 30000 in
private theorem p2665 : Good weight ⟨44,29,33091215,65343454⟩ := join_good p2663 p2664

set_option maxRecDepth 30000 in
private theorem p2666 : Good weight ⟨45,29,38036925,75409831⟩ := move_good p2537 45

set_option maxRecDepth 30000 in
private theorem p2667 : Good weight ⟨45,29,33091215,75409831⟩ := join_good p2665 p2666

set_option maxRecDepth 30000 in
private theorem p2668 : Good weight ⟨46,29,38796360,85923053⟩ := move_good p2539 46

set_option maxRecDepth 30000 in
private theorem p2669 : Good weight ⟨46,29,33091215,85923053⟩ := join_good p2667 p2668

set_option maxRecDepth 30000 in
private theorem p2670 : Good weight ⟨47,29,39191446,96841068⟩ := move_good p2541 47

set_option maxRecDepth 30000 in
private theorem p2671 : Good weight ⟨47,29,33091215,96841068⟩ := join_good p2669 p2670

set_option maxRecDepth 30000 in
private theorem p2672 : Good weight ⟨48,29,40013267,108326832⟩ := move_good p2543 48

set_option maxRecDepth 30000 in
private theorem p2673 : Good weight ⟨48,29,33091215,108326832⟩ := join_good p2671 p2672

set_option maxRecDepth 30000 in
private theorem p2674 : Good weight ⟨49,29,41327905,120852344⟩ := move_good p2545 49

set_option maxRecDepth 30000 in
private theorem p2675 : Good weight ⟨49,29,33091215,120852344⟩ := join_good p2673 p2674

set_option maxRecDepth 30000 in
private theorem p2676 : Good weight ⟨50,29,41788713,133232996⟩ := move_good p2547 50

set_option maxRecDepth 30000 in
private theorem p2677 : Good weight ⟨50,29,33091215,133232996⟩ := join_good p2675 p2676

set_option maxRecDepth 30000 in
private theorem p2678 : Good weight ⟨51,29,44270894,147735227⟩ := move_good p2549 51

set_option maxRecDepth 30000 in
private theorem p2679 : Good weight ⟨51,29,33091215,147735227⟩ := join_good p2677 p2678

set_option maxRecDepth 30000 in
private theorem p2680 : Good weight ⟨52,29,45909829,163847877⟩ := move_good p2551 52

set_option maxRecDepth 30000 in
private theorem p2681 : Good weight ⟨52,29,33091215,163847877⟩ := join_good p2679 p2680

set_option maxRecDepth 30000 in
private theorem p2682 : Good weight ⟨53,29,47667663,181230199⟩ := move_good p2553 53

set_option maxRecDepth 30000 in
private theorem p2683 : Good weight ⟨53,29,33091215,181230199⟩ := join_good p2681 p2682

set_option maxRecDepth 30000 in
private theorem p2684 : Good weight ⟨54,29,49550012,199977265⟩ := move_good p2555 54

set_option maxRecDepth 30000 in
private theorem p2685 : Good weight ⟨54,29,33091215,199977265⟩ := join_good p2683 p2684

set_option maxRecDepth 30000 in
private theorem p2686 : Good weight ⟨55,29,50206121,219239623⟩ := move_good p2557 55

set_option maxRecDepth 30000 in
private theorem p2687 : Good weight ⟨55,29,33091215,219239623⟩ := join_good p2685 p2686

set_option maxRecDepth 30000 in
private theorem p2688 : Good weight ⟨56,29,52263450,239592350⟩ := move_good p2559 56

set_option maxRecDepth 30000 in
private theorem p2689 : Good weight ⟨56,29,33091215,239592350⟩ := join_good p2687 p2688

set_option maxRecDepth 30000 in
private theorem p2690 : Good weight ⟨57,29,53711367,261837678⟩ := move_good p2561 57

set_option maxRecDepth 30000 in
private theorem p2691 : Good weight ⟨57,29,33091215,261837678⟩ := join_good p2689 p2690

set_option maxRecDepth 30000 in
private theorem p2692 : Good weight ⟨58,29,54458902,283204629⟩ := move_good p2563 58

set_option maxRecDepth 30000 in
private theorem p2693 : Good weight ⟨58,29,33091215,283204629⟩ := join_good p2691 p2692

set_option maxRecDepth 30000 in
private theorem p2694 : Good weight ⟨59,29,58441414,308975938⟩ := move_good p2565 59

set_option maxRecDepth 30000 in
private theorem p2695 : Good weight ⟨59,29,33091215,308975938⟩ := join_good p2693 p2694

set_option maxRecDepth 30000 in
private theorem p2696 : Good weight ⟨60,29,64744844,340164225⟩ := move_good p2567 60

set_option maxRecDepth 30000 in
private theorem p2697 : Good weight ⟨60,29,33091215,340164225⟩ := join_good p2695 p2696

set_option maxRecDepth 30000 in
private theorem p2698 : Good weight ⟨61,29,66711835,394249104⟩ := move_good p2569 61

set_option maxRecDepth 30000 in
private theorem p2699 : Good weight ⟨61,29,33091215,394249104⟩ := join_good p2697 p2698

set_option maxRecDepth 30000 in
private theorem p2700 : Good weight ⟨62,29,67724223,430206532⟩ := move_good p2571 62

set_option maxRecDepth 30000 in
private theorem p2701 : Good weight ⟨62,29,33091215,430206532⟩ := join_good p2699 p2700

set_option maxRecDepth 30000 in
private theorem p2702 : Good weight ⟨63,29,69808032,467204965⟩ := move_good p2573 63

set_option maxRecDepth 30000 in
private theorem p2703 : Good weight ⟨63,29,33091215,467204965⟩ := join_good p2701 p2702

set_option maxRecDepth 30000 in
private theorem p2704 : Good weight ⟨64,29,77747922,510787178⟩ := move_good p2575 64

set_option maxRecDepth 30000 in
private theorem p2705 : Good weight ⟨64,29,33091215,510787178⟩ := join_good p2703 p2704

set_option maxRecDepth 30000 in
private theorem p2706 : Good weight ⟨65,29,81474193,559127643⟩ := move_good p2577 65

set_option maxRecDepth 30000 in
private theorem p2707 : Good weight ⟨65,29,33091215,559127643⟩ := join_good p2705 p2706

set_option maxRecDepth 30000 in
private theorem p2708 : Good weight ⟨66,29,88142566,612889569⟩ := move_good p2579 66

set_option maxRecDepth 30000 in
private theorem p2709 : Good weight ⟨66,29,33091215,612889569⟩ := join_good p2707 p2708

set_option maxRecDepth 30000 in
private theorem p2710 : Good weight ⟨67,29,89547384,666651745⟩ := move_good p2581 67

set_option maxRecDepth 30000 in
private theorem p2711 : Good weight ⟨67,29,33091215,666651745⟩ := join_good p2709 p2710

set_option maxRecDepth 30000 in
private theorem p2712 : Good weight ⟨68,29,92430381,723872409⟩ := move_good p2583 68

set_option maxRecDepth 30000 in
private theorem p2713 : Good weight ⟨68,29,33091215,723872409⟩ := join_good p2711 p2712

set_option maxRecDepth 30000 in
private theorem p2714 : Good weight ⟨69,29,96942503,784141870⟩ := move_good p2585 69

set_option maxRecDepth 30000 in
private theorem p2715 : Good weight ⟨69,29,33091215,784141870⟩ := join_good p2713 p2714

set_option maxRecDepth 30000 in
private theorem p2716 : Good weight ⟨70,29,103320897,847885094⟩ := move_good p2587 70

set_option maxRecDepth 30000 in
private theorem p2717 : Good weight ⟨70,29,33091215,847885094⟩ := join_good p2715 p2716

set_option maxRecDepth 30000 in
private theorem p2718 : Good weight ⟨71,29,108386530,919474403⟩ := move_good p2589 71

set_option maxRecDepth 30000 in
private theorem p2719 : Good weight ⟨71,29,33091215,919474403⟩ := join_good p2717 p2718

set_option maxRecDepth 30000 in
private theorem p2720 : Good weight ⟨72,29,113702606,992246592⟩ := move_good p2591 72

set_option maxRecDepth 30000 in
private theorem p2721 : Good weight ⟨72,29,33091215,992246592⟩ := join_good p2719 p2720

set_option maxRecDepth 30000 in
private theorem p2722 : Good weight ⟨73,29,117389797,1069173274⟩ := move_good p2593 73

set_option maxRecDepth 30000 in
private theorem p2723 : Good weight ⟨73,29,33091215,1069173274⟩ := join_good p2721 p2722

set_option maxRecDepth 30000 in
private theorem p2724 : Good weight ⟨74,29,123141390,1148926795⟩ := move_good p2595 74

set_option maxRecDepth 30000 in
private theorem p2725 : Good weight ⟨74,29,33091215,1148926795⟩ := join_good p2723 p2724

set_option maxRecDepth 30000 in
private theorem p2726 : Good weight ⟨75,29,131235356,1238160027⟩ := move_good p2597 75

set_option maxRecDepth 30000 in
private theorem p2727 : Good weight ⟨75,29,33091215,1238160027⟩ := join_good p2725 p2726

set_option maxRecDepth 30000 in
private theorem p2728 : Good weight ⟨76,29,135470209,1329693552⟩ := move_good p2599 76

set_option maxRecDepth 30000 in
private theorem p2729 : Good weight ⟨76,29,33091215,1329693552⟩ := join_good p2727 p2728

set_option maxRecDepth 30000 in
private theorem p2730 : Good weight ⟨77,29,144328423,1427014982⟩ := move_good p2601 77

set_option maxRecDepth 30000 in
private theorem p2731 : Good weight ⟨77,29,33091215,1427014982⟩ := join_good p2729 p2730

set_option maxRecDepth 30000 in
private theorem p2732 : Good weight ⟨39,29,32247987,32267267⟩ := move_good p2417 39

set_option maxRecDepth 30000 in
private theorem p2733 : Good weight ⟨41,30,38029187,38048467⟩ := move_good p2732 41

set_option maxRecDepth 30000 in
private theorem p2734 : Good weight ⟨39,29,32486914,32526409⟩ := move_good p2431 39

set_option maxRecDepth 30000 in
private theorem p2735 : Good weight ⟨40,30,38032178,38071673⟩ := move_good p2734 40

set_option maxRecDepth 30000 in
private theorem p2736 : Good weight ⟨39,29,32285845,32302626⟩ := move_good p2423 39

set_option maxRecDepth 30000 in
private theorem p2737 : Good weight ⟨41,30,38067045,38083826⟩ := move_good p2736 41

set_option maxRecDepth 30000 in
private theorem p2738 : Good weight ⟨39,29,32526411,32566384⟩ := move_good p2435 39

set_option maxRecDepth 30000 in
private theorem p2739 : Good weight ⟨40,30,38071675,38111648⟩ := move_good p2738 40

set_option maxRecDepth 30000 in
private theorem p2740 : Good weight ⟨38,28,27831723,27861645⟩ := move_good p2432 38

set_option maxRecDepth 30000 in
private theorem p2741 : Good weight ⟨39,29,32303736,32333658⟩ := move_good p2740 39

set_option maxRecDepth 30000 in
private theorem p2742 : Good weight ⟨41,30,38084936,38114858⟩ := move_good p2741 41

set_option maxRecDepth 30000 in
private theorem p2743 : Good weight ⟨38,28,28094373,28125438⟩ := move_good p2457 38

set_option maxRecDepth 30000 in
private theorem p2744 : Good weight ⟨39,29,32566386,32597451⟩ := move_good p2743 39

set_option maxRecDepth 30000 in
private theorem p2745 : Good weight ⟨40,30,38111650,38142715⟩ := move_good p2744 40

set_option maxRecDepth 30000 in
private theorem p2746 : Good weight ⟨39,29,32333660,32483574⟩ := move_good p2428 39

set_option maxRecDepth 30000 in
private theorem p2747 : Good weight ⟨41,30,38114860,38264774⟩ := move_good p2746 41

set_option maxRecDepth 30000 in
private theorem p2748 : Good weight ⟨41,30,38029187,38071673⟩ := join_good p2733 p2735

set_option maxRecDepth 30000 in
private theorem p2749 : Good weight ⟨41,30,38029187,38083826⟩ := join_good p2748 p2737

set_option maxRecDepth 30000 in
private theorem p2750 : Good weight ⟨41,30,38029187,38111648⟩ := join_good p2749 p2739

set_option maxRecDepth 30000 in
private theorem p2751 : Good weight ⟨41,30,38029187,38114858⟩ := join_good p2750 p2742

set_option maxRecDepth 30000 in
private theorem p2752 : Good weight ⟨41,30,38029187,38142715⟩ := join_good p2751 p2745

set_option maxRecDepth 30000 in
private theorem p2753 : Good weight ⟨41,30,38029187,38264774⟩ := join_good p2752 p2747

set_option maxRecDepth 30000 in
private theorem p2754 : Good weight ⟨38,28,27498037,27530951⟩ := move_good p2630 38

set_option maxRecDepth 30000 in
private theorem p2755 : Good weight ⟨39,29,31970050,32002964⟩ := move_good p2754 39

set_option maxRecDepth 30000 in
private theorem p2756 : Good weight ⟨42,30,38245627,38278541⟩ := move_good p2755 42

set_option maxRecDepth 30000 in
private theorem p2757 : Good weight ⟨38,28,28247942,28277304⟩ := move_good p2481 38

set_option maxRecDepth 30000 in
private theorem p2758 : Good weight ⟨39,29,32719955,32749317⟩ := move_good p2757 39

set_option maxRecDepth 30000 in
private theorem p2759 : Good weight ⟨40,30,38265219,38294581⟩ := move_good p2758 40

set_option maxRecDepth 30000 in
private theorem p2760 : Good weight ⟨41,30,38268114,38307609⟩ := move_good p2734 41

set_option maxRecDepth 30000 in
private theorem p2761 : Good weight ⟨39,29,32749319,32791986⟩ := move_good p2456 39

set_option maxRecDepth 30000 in
private theorem p2762 : Good weight ⟨40,30,38294583,38337250⟩ := move_good p2761 40

set_option maxRecDepth 30000 in
private theorem p2763 : Good weight ⟨41,30,38307611,38347584⟩ := move_good p2738 41

set_option maxRecDepth 30000 in
private theorem p2764 : Good weight ⟨38,28,28319975,28331695⟩ := move_good p2309 38

set_option maxRecDepth 30000 in
private theorem p2765 : Good weight ⟨39,29,32791988,32803708⟩ := move_good p2764 39

set_option maxRecDepth 30000 in
private theorem p2766 : Good weight ⟨40,30,38337252,38348972⟩ := move_good p2765 40

set_option maxRecDepth 30000 in
private theorem p2767 : Good weight ⟨41,30,38347586,38378651⟩ := move_good p2744 41

set_option maxRecDepth 30000 in
private theorem p2768 : Good weight ⟨38,28,28358101,28402360⟩ := move_good p2322 38

set_option maxRecDepth 30000 in
private theorem p2769 : Good weight ⟨39,29,32830114,32874373⟩ := move_good p2768 39

set_option maxRecDepth 30000 in
private theorem p2770 : Good weight ⟨40,30,38375378,38419637⟩ := move_good p2769 40

set_option maxRecDepth 30000 in
private theorem p2771 : Good weight ⟨39,29,32635438,32699474⟩ := move_good p2446 39

set_option maxRecDepth 30000 in
private theorem p2772 : Good weight ⟨41,30,38416638,38480674⟩ := move_good p2771 41

set_option maxRecDepth 30000 in
private theorem p2773 : Good weight ⟨39,29,32916645,32948026⟩ := move_good p2497 39

set_option maxRecDepth 30000 in
private theorem p2774 : Good weight ⟨40,30,38461909,38493290⟩ := move_good p2773 40

set_option maxRecDepth 30000 in
private theorem p2775 : Good weight ⟨41,30,38265219,38307609⟩ := join_good p2759 p2760

set_option maxRecDepth 30000 in
private theorem p2776 : Good weight ⟨41,30,38265219,38337250⟩ := join_good p2775 p2762

set_option maxRecDepth 30000 in
private theorem p2777 : Good weight ⟨41,30,38265219,38347584⟩ := join_good p2776 p2763

set_option maxRecDepth 30000 in
private theorem p2778 : Good weight ⟨41,30,38265219,38348972⟩ := join_good p2777 p2766

set_option maxRecDepth 30000 in
private theorem p2779 : Good weight ⟨41,30,38265219,38378651⟩ := join_good p2778 p2767

set_option maxRecDepth 30000 in
private theorem p2780 : Good weight ⟨41,30,38265219,38419637⟩ := join_good p2779 p2770

set_option maxRecDepth 30000 in
private theorem p2781 : Good weight ⟨41,30,38265219,38480674⟩ := join_good p2780 p2772

set_option maxRecDepth 30000 in
private theorem p2782 : Good weight ⟨41,30,38265219,38493290⟩ := join_good p2781 p2774

set_option maxRecDepth 30000 in
private theorem p2783 : Good weight ⟨39,29,32204882,32240254⟩ := move_good p2413 39

set_option maxRecDepth 30000 in
private theorem p2784 : Good weight ⟨42,30,38480459,38515831⟩ := move_good p2783 42

set_option maxRecDepth 30000 in
private theorem p2785 : Good weight ⟨39,29,32948028,33001169⟩ := move_good p2507 39

set_option maxRecDepth 30000 in
private theorem p2786 : Good weight ⟨40,30,38493292,38546433⟩ := move_good p2785 40

set_option maxRecDepth 30000 in
private theorem p2787 : Good weight ⟨41,30,38530519,38573186⟩ := move_good p2761 41

set_option maxRecDepth 30000 in
private theorem p2788 : Good weight ⟨30,20,6050446,6070740⟩ := by
  have eq : flip weight ⟨30,10,1927091,1947385⟩ = ⟨30,20,6050446,6070740⟩ := by decide +kernel
  exact eq ▸ flip_good p453

set_option maxRecDepth 30000 in
private theorem p2789 : Good weight ⟨31,21,7605867,7626161⟩ := move_good p2788 31

set_option maxRecDepth 30000 in
private theorem p2790 : Good weight ⟨32,22,9659552,9679846⟩ := move_good p2789 32

set_option maxRecDepth 30000 in
private theorem p2791 : Good weight ⟨33,23,11825742,11846036⟩ := move_good p2790 33

set_option maxRecDepth 30000 in
private theorem p2792 : Good weight ⟨34,24,14357297,14377591⟩ := move_good p2791 34

set_option maxRecDepth 30000 in
private theorem p2793 : Good weight ⟨35,25,17298596,17318890⟩ := move_good p2792 35

set_option maxRecDepth 30000 in
private theorem p2794 : Good weight ⟨36,26,20539414,20559708⟩ := move_good p2793 36

set_option maxRecDepth 30000 in
private theorem p2795 : Good weight ⟨37,27,24271685,24291979⟩ := move_good p2794 37

set_option maxRecDepth 30000 in
private theorem p2796 : Good weight ⟨38,28,28549292,28569586⟩ := move_good p2795 38

set_option maxRecDepth 30000 in
private theorem p2797 : Good weight ⟨39,29,33021305,33041599⟩ := move_good p2796 39

set_option maxRecDepth 30000 in
private theorem p2798 : Good weight ⟨40,30,38566569,38586863⟩ := move_good p2797 40

set_option maxRecDepth 30000 in
private theorem p2799 : Good weight ⟨38,28,28331697,28358099⟩ := move_good p2312 38

set_option maxRecDepth 30000 in
private theorem p2800 : Good weight ⟨39,29,32803710,32830112⟩ := move_good p2799 39

set_option maxRecDepth 30000 in
private theorem p2801 : Good weight ⟨41,30,38584910,38611312⟩ := move_good p2800 41

set_option maxRecDepth 30000 in
private theorem p2802 : Good weight ⟨30,20,6085328,6103409⟩ := by
  have eq : flip weight ⟨30,10,1894422,1912503⟩ = ⟨30,20,6085328,6103409⟩ := by decide +kernel
  exact eq ▸ flip_good p475

set_option maxRecDepth 30000 in
private theorem p2803 : Good weight ⟨31,21,7640749,7658830⟩ := move_good p2802 31

set_option maxRecDepth 30000 in
private theorem p2804 : Good weight ⟨32,22,9694434,9712515⟩ := move_good p2803 32

set_option maxRecDepth 30000 in
private theorem p2805 : Good weight ⟨33,23,11860624,11878705⟩ := move_good p2804 33

set_option maxRecDepth 30000 in
private theorem p2806 : Good weight ⟨34,24,14392179,14410260⟩ := move_good p2805 34

set_option maxRecDepth 30000 in
private theorem p2807 : Good weight ⟨35,25,17333478,17351559⟩ := move_good p2806 35

set_option maxRecDepth 30000 in
private theorem p2808 : Good weight ⟨36,26,20574296,20592377⟩ := move_good p2807 36

set_option maxRecDepth 30000 in
private theorem p2809 : Good weight ⟨37,27,24306567,24324648⟩ := move_good p2808 37

set_option maxRecDepth 30000 in
private theorem p2810 : Good weight ⟨38,28,28584174,28602255⟩ := move_good p2809 38

set_option maxRecDepth 30000 in
private theorem p2811 : Good weight ⟨39,29,33056187,33074268⟩ := move_good p2810 39

set_option maxRecDepth 30000 in
private theorem p2812 : Good weight ⟨40,30,38601451,38619532⟩ := move_good p2811 40

set_option maxRecDepth 30000 in
private theorem p2813 : Good weight ⟨41,30,38611314,38655573⟩ := move_good p2769 41

set_option maxRecDepth 30000 in
private theorem p2814 : Good weight ⟨41,30,38493292,38573186⟩ := join_good p2786 p2787

set_option maxRecDepth 30000 in
private theorem p2815 : Good weight ⟨41,30,38493292,38586863⟩ := join_good p2814 p2798

set_option maxRecDepth 30000 in
private theorem p2816 : Good weight ⟨41,30,38493292,38611312⟩ := join_good p2815 p2801

set_option maxRecDepth 30000 in
private theorem p2817 : Good weight ⟨41,30,38493292,38619532⟩ := join_good p2816 p2812

set_option maxRecDepth 30000 in
private theorem p2818 : Good weight ⟨41,30,38493292,38655573⟩ := join_good p2817 p2813

set_option maxRecDepth 30000 in
private theorem p2819 : Good weight ⟨42,30,38609237,38759151⟩ := move_good p2746 42

set_option maxRecDepth 30000 in
private theorem p2820 : Good weight ⟨30,20,5913257,5945784⟩ := by
  have eq : flip weight ⟨30,10,2052047,2084574⟩ = ⟨30,20,5913257,5945784⟩ := by decide +kernel
  exact eq ▸ flip_good p466

set_option maxRecDepth 30000 in
private theorem p2821 : Good weight ⟨31,21,7468678,7501205⟩ := move_good p2820 31

set_option maxRecDepth 30000 in
private theorem p2822 : Good weight ⟨32,22,9522363,9554890⟩ := move_good p2821 32

set_option maxRecDepth 30000 in
private theorem p2823 : Good weight ⟨33,23,11688553,11721080⟩ := move_good p2822 33

set_option maxRecDepth 30000 in
private theorem p2824 : Good weight ⟨34,24,14220108,14252635⟩ := move_good p2823 34

set_option maxRecDepth 30000 in
private theorem p2825 : Good weight ⟨35,25,17161407,17193934⟩ := move_good p2824 35

set_option maxRecDepth 30000 in
private theorem p2826 : Good weight ⟨36,26,20402225,20434752⟩ := move_good p2825 36

set_option maxRecDepth 30000 in
private theorem p2827 : Good weight ⟨37,27,24134496,24167023⟩ := move_good p2826 37

set_option maxRecDepth 30000 in
private theorem p2828 : Good weight ⟨38,28,28412103,28444630⟩ := move_good p2827 38

set_option maxRecDepth 30000 in
private theorem p2829 : Good weight ⟨39,29,32884116,32916643⟩ := move_good p2828 39

set_option maxRecDepth 30000 in
private theorem p2830 : Good weight ⟨38,28,27352281,27375233⟩ := move_good p2615 38

set_option maxRecDepth 30000 in
private theorem p2831 : Good weight ⟨40,29,32897545,32920497⟩ := move_good p2830 40

set_option maxRecDepth 30000 in
private theorem p2832 : Good weight ⟨35,25,16142713,16167837⟩ := move_good p2160 35

set_option maxRecDepth 30000 in
private theorem p2833 : Good weight ⟨36,26,19383531,19408655⟩ := move_good p2832 36

set_option maxRecDepth 30000 in
private theorem p2834 : Good weight ⟨37,27,23115802,23140926⟩ := move_good p2833 37

set_option maxRecDepth 30000 in
private theorem p2835 : Good weight ⟨38,28,27393409,27418533⟩ := move_good p2834 38

set_option maxRecDepth 30000 in
private theorem p2836 : Good weight ⟨40,29,32938673,32963797⟩ := move_good p2835 40

set_option maxRecDepth 30000 in
private theorem p2837 : Good weight ⟨37,27,23165401,23188774⟩ := move_good p2438 37

set_option maxRecDepth 30000 in
private theorem p2838 : Good weight ⟨38,28,27443008,27466381⟩ := move_good p2837 38

set_option maxRecDepth 30000 in
private theorem p2839 : Good weight ⟨40,29,32988272,33011645⟩ := move_good p2838 40

set_option maxRecDepth 30000 in
private theorem p2840 : Good weight ⟨40,29,32884116,32920497⟩ := join_good p2829 p2831

set_option maxRecDepth 30000 in
private theorem p2841 : Good weight ⟨40,29,32884116,32948026⟩ := join_good p2840 p2773

set_option maxRecDepth 30000 in
private theorem p2842 : Good weight ⟨40,29,32884116,32963797⟩ := join_good p2841 p2836

set_option maxRecDepth 30000 in
private theorem p2843 : Good weight ⟨40,29,32884116,33001169⟩ := join_good p2842 p2785

set_option maxRecDepth 30000 in
private theorem p2844 : Good weight ⟨40,29,32884116,33011645⟩ := join_good p2843 p2839

set_option maxRecDepth 30000 in
private theorem p2845 : Good weight ⟨41,30,38665316,38792845⟩ := move_good p2844 41

set_option maxRecDepth 30000 in
private theorem p2846 : Good weight ⟨42,30,38762491,38801986⟩ := move_good p2734 42

set_option maxRecDepth 30000 in
private theorem p2847 : Good weight ⟨37,27,23188776,23200942⟩ := move_good p2448 37

set_option maxRecDepth 30000 in
private theorem p2848 : Good weight ⟨38,28,27466383,27478549⟩ := move_good p2847 38

set_option maxRecDepth 30000 in
private theorem p2849 : Good weight ⟨40,29,33011647,33023813⟩ := move_good p2848 40

set_option maxRecDepth 30000 in
private theorem p2850 : Good weight ⟨40,29,33023815,33043299⟩ := move_good p2653 40

set_option maxRecDepth 30000 in
private theorem p2851 : Good weight ⟨40,29,33011647,33041599⟩ := join_good p2849 p2797

set_option maxRecDepth 30000 in
private theorem p2852 : Good weight ⟨40,29,33011647,33043299⟩ := join_good p2851 p2850

set_option maxRecDepth 30000 in
private theorem p2853 : Good weight ⟨41,30,38792847,38824499⟩ := move_good p2852 41

set_option maxRecDepth 30000 in
private theorem p2854 : Good weight ⟨42,30,38801988,38841961⟩ := move_good p2738 42

set_option maxRecDepth 30000 in
private theorem p2855 : Good weight ⟨40,29,33043301,33076215⟩ := move_good p2754 40

set_option maxRecDepth 30000 in
private theorem p2856 : Good weight ⟨30,20,6103411,6116841⟩ := by
  have eq : flip weight ⟨30,10,1880990,1894420⟩ = ⟨30,20,6103411,6116841⟩ := by decide +kernel
  exact eq ▸ flip_good p446

set_option maxRecDepth 30000 in
private theorem p2857 : Good weight ⟨31,21,7658832,7672262⟩ := move_good p2856 31

set_option maxRecDepth 30000 in
private theorem p2858 : Good weight ⟨32,22,9712517,9725947⟩ := move_good p2857 32

set_option maxRecDepth 30000 in
private theorem p2859 : Good weight ⟨33,23,11878707,11892137⟩ := move_good p2858 33

set_option maxRecDepth 30000 in
private theorem p2860 : Good weight ⟨34,24,14410262,14423692⟩ := move_good p2859 34

set_option maxRecDepth 30000 in
private theorem p2861 : Good weight ⟨35,25,17351561,17364991⟩ := move_good p2860 35

set_option maxRecDepth 30000 in
private theorem p2862 : Good weight ⟨36,26,20592379,20605809⟩ := move_good p2861 36

set_option maxRecDepth 30000 in
private theorem p2863 : Good weight ⟨37,27,24324650,24338080⟩ := move_good p2862 37

set_option maxRecDepth 30000 in
private theorem p2864 : Good weight ⟨38,28,28602257,28615687⟩ := move_good p2863 38

set_option maxRecDepth 30000 in
private theorem p2865 : Good weight ⟨39,29,33074270,33087700⟩ := move_good p2864 39

set_option maxRecDepth 30000 in
private theorem p2866 : Good weight ⟨40,29,33043301,33087700⟩ := join_good p2855 p2865

set_option maxRecDepth 30000 in
private theorem p2867 : Good weight ⟨41,30,38824501,38868900⟩ := move_good p2866 41

set_option maxRecDepth 30000 in
private theorem p2868 : Good weight ⟨42,30,38841963,38873028⟩ := move_good p2744 42

set_option maxRecDepth 30000 in
private theorem p2869 : Good weight ⟨41,30,38872415,39058460⟩ := move_good p2649 41

set_option maxRecDepth 30000 in
private theorem p2870 : Good weight ⟨42,30,39024896,39067563⟩ := move_good p2761 42

set_option maxRecDepth 30000 in
private theorem p2871 : Good weight ⟨41,30,39059333,44498180⟩ := move_good p2655 41

set_option maxRecDepth 30000 in
private theorem p2872 : Good weight ⟨42,30,39366792,50906157⟩ := move_good p2659 42

set_option maxRecDepth 30000 in
private theorem p2873 : Good weight ⟨42,30,38029187,38278541⟩ := join_good p2753 p2756

set_option maxRecDepth 30000 in
private theorem p2874 : Good weight ⟨42,30,38029187,38493290⟩ := join_good p2873 p2782

set_option maxRecDepth 30000 in
private theorem p2875 : Good weight ⟨42,30,38029187,38515831⟩ := join_good p2874 p2784

set_option maxRecDepth 30000 in
private theorem p2876 : Good weight ⟨42,30,38029187,38655573⟩ := join_good p2875 p2818

set_option maxRecDepth 30000 in
private theorem p2877 : Good weight ⟨42,30,38029187,38759151⟩ := join_good p2876 p2819

set_option maxRecDepth 30000 in
private theorem p2878 : Good weight ⟨42,30,38029187,38792845⟩ := join_good p2877 p2845

set_option maxRecDepth 30000 in
private theorem p2879 : Good weight ⟨42,30,38029187,38801986⟩ := join_good p2878 p2846

set_option maxRecDepth 30000 in
private theorem p2880 : Good weight ⟨42,30,38029187,38824499⟩ := join_good p2879 p2853

set_option maxRecDepth 30000 in
private theorem p2881 : Good weight ⟨42,30,38029187,38841961⟩ := join_good p2880 p2854

set_option maxRecDepth 30000 in
private theorem p2882 : Good weight ⟨42,30,38029187,38868900⟩ := join_good p2881 p2867

set_option maxRecDepth 30000 in
private theorem p2883 : Good weight ⟨42,30,38029187,38873028⟩ := join_good p2882 p2868

set_option maxRecDepth 30000 in
private theorem p2884 : Good weight ⟨42,30,38029187,39058460⟩ := join_good p2883 p2869

set_option maxRecDepth 30000 in
private theorem p2885 : Good weight ⟨42,30,38029187,39067563⟩ := join_good p2884 p2870

set_option maxRecDepth 30000 in
private theorem p2886 : Good weight ⟨42,30,38029187,44498180⟩ := join_good p2885 p2871

set_option maxRecDepth 30000 in
private theorem p2887 : Good weight ⟨42,30,38029187,50906157⟩ := join_good p2886 p2872

set_option maxRecDepth 30000 in
private theorem p2888 : Good weight ⟨43,30,39625545,57479591⟩ := move_good p2661 43

set_option maxRecDepth 30000 in
private theorem p2889 : Good weight ⟨43,30,38029187,57479591⟩ := join_good p2887 p2888

set_option maxRecDepth 30000 in
private theorem p2890 : Good weight ⟨44,30,41350046,65625971⟩ := move_good p2663 44

set_option maxRecDepth 30000 in
private theorem p2891 : Good weight ⟨44,30,38029187,65625971⟩ := join_good p2889 p2890

set_option maxRecDepth 30000 in
private theorem p2892 : Good weight ⟨45,30,43395271,75647510⟩ := move_good p2665 45

set_option maxRecDepth 30000 in
private theorem p2893 : Good weight ⟨45,30,38029187,75647510⟩ := join_good p2891 p2892

set_option maxRecDepth 30000 in
private theorem p2894 : Good weight ⟨46,30,44154706,86473322⟩ := move_good p2667 46

set_option maxRecDepth 30000 in
private theorem p2895 : Good weight ⟨46,30,38029187,86473322⟩ := join_good p2893 p2894

set_option maxRecDepth 30000 in
private theorem p2896 : Good weight ⟨47,30,44549792,97381630⟩ := move_good p2669 47

set_option maxRecDepth 30000 in
private theorem p2897 : Good weight ⟨47,30,38029187,97381630⟩ := join_good p2895 p2896

set_option maxRecDepth 30000 in
private theorem p2898 : Good weight ⟨48,30,45371613,109121466⟩ := move_good p2671 48

set_option maxRecDepth 30000 in
private theorem p2899 : Good weight ⟨48,30,38029187,109121466⟩ := join_good p2897 p2898

set_option maxRecDepth 30000 in
private theorem p2900 : Good weight ⟨49,30,46686251,121921868⟩ := move_good p2673 49

set_option maxRecDepth 30000 in
private theorem p2901 : Good weight ⟨49,30,38029187,121921868⟩ := join_good p2899 p2900

set_option maxRecDepth 30000 in
private theorem p2902 : Good weight ⟨50,30,47147059,134908188⟩ := move_good p2675 50

set_option maxRecDepth 30000 in
private theorem p2903 : Good weight ⟨50,30,38029187,134908188⟩ := join_good p2901 p2902

set_option maxRecDepth 30000 in
private theorem p2904 : Good weight ⟨51,30,49629240,149771021⟩ := move_good p2677 51

set_option maxRecDepth 30000 in
private theorem p2905 : Good weight ⟨51,30,38029187,149771021⟩ := join_good p2903 p2904

set_option maxRecDepth 30000 in
private theorem p2906 : Good weight ⟨52,30,51268175,165912187⟩ := move_good p2679 52

set_option maxRecDepth 30000 in
private theorem p2907 : Good weight ⟨52,30,38029187,165912187⟩ := join_good p2905 p2906

set_option maxRecDepth 30000 in
private theorem p2908 : Good weight ⟨53,30,53026009,183782671⟩ := move_good p2681 53

set_option maxRecDepth 30000 in
private theorem p2909 : Good weight ⟨53,30,38029187,183782671⟩ := join_good p2907 p2908

set_option maxRecDepth 30000 in
private theorem p2910 : Good weight ⟨54,30,54908358,203047342⟩ := move_good p2683 54

set_option maxRecDepth 30000 in
private theorem p2911 : Good weight ⟨54,30,38029187,203047342⟩ := join_good p2909 p2910

set_option maxRecDepth 30000 in
private theorem p2912 : Good weight ⟨55,30,55564467,222450517⟩ := move_good p2685 55

set_option maxRecDepth 30000 in
private theorem p2913 : Good weight ⟨55,30,38029187,222450517⟩ := join_good p2911 p2912

set_option maxRecDepth 30000 in
private theorem p2914 : Good weight ⟨56,30,57621796,243770204⟩ := move_good p2687 56

set_option maxRecDepth 30000 in
private theorem p2915 : Good weight ⟨56,30,38029187,243770204⟩ := join_good p2913 p2914

set_option maxRecDepth 30000 in
private theorem p2916 : Good weight ⟨57,30,59069713,265570848⟩ := move_good p2689 57

set_option maxRecDepth 30000 in
private theorem p2917 : Good weight ⟨57,30,38029187,265570848⟩ := join_good p2915 p2916

set_option maxRecDepth 30000 in
private theorem p2918 : Good weight ⟨58,30,59817248,288563711⟩ := move_good p2691 58

set_option maxRecDepth 30000 in
private theorem p2919 : Good weight ⟨58,30,38029187,288563711⟩ := join_good p2917 p2918

set_option maxRecDepth 30000 in
private theorem p2920 : Good weight ⟨59,30,63799760,313913174⟩ := move_good p2693 59

set_option maxRecDepth 30000 in
private theorem p2921 : Good weight ⟨59,30,38029187,313913174⟩ := join_good p2919 p2920

set_option maxRecDepth 30000 in
private theorem p2922 : Good weight ⟨60,30,70103190,345987913⟩ := move_good p2695 60

set_option maxRecDepth 30000 in
private theorem p2923 : Good weight ⟨60,30,38029187,345987913⟩ := join_good p2921 p2922

set_option maxRecDepth 30000 in
private theorem p2924 : Good weight ⟨61,30,72070181,379143191⟩ := move_good p2697 61

set_option maxRecDepth 30000 in
private theorem p2925 : Good weight ⟨61,30,38029187,379143191⟩ := join_good p2923 p2924

set_option maxRecDepth 30000 in
private theorem p2926 : Good weight ⟨62,30,73082569,434240458⟩ := move_good p2699 62

set_option maxRecDepth 30000 in
private theorem p2927 : Good weight ⟨62,30,38029187,434240458⟩ := join_good p2925 p2926

set_option maxRecDepth 30000 in
private theorem p2928 : Good weight ⟨63,30,75166378,472281695⟩ := move_good p2701 63

set_option maxRecDepth 30000 in
private theorem p2929 : Good weight ⟨63,30,38029187,472281695⟩ := join_good p2927 p2928

set_option maxRecDepth 30000 in
private theorem p2930 : Good weight ⟨64,30,83106268,517220018⟩ := move_good p2703 64

set_option maxRecDepth 30000 in
private theorem p2931 : Good weight ⟨64,30,38029187,517220018⟩ := join_good p2929 p2930

set_option maxRecDepth 30000 in
private theorem p2932 : Good weight ⟨65,30,86832539,564528502⟩ := move_good p2705 65

set_option maxRecDepth 30000 in
private theorem p2933 : Good weight ⟨65,30,38029187,564528502⟩ := join_good p2931 p2932

set_option maxRecDepth 30000 in
private theorem p2934 : Good weight ⟨66,30,93500912,619537340⟩ := move_good p2707 66

set_option maxRecDepth 30000 in
private theorem p2935 : Good weight ⟨66,30,38029187,619537340⟩ := join_good p2933 p2934

set_option maxRecDepth 30000 in
private theorem p2936 : Good weight ⟨67,30,94905730,674704084⟩ := move_good p2709 67

set_option maxRecDepth 30000 in
private theorem p2937 : Good weight ⟨67,30,38029187,674704084⟩ := join_good p2935 p2936

set_option maxRecDepth 30000 in
private theorem p2938 : Good weight ⟨68,30,97788727,731349257⟩ := move_good p2711 68

set_option maxRecDepth 30000 in
private theorem p2939 : Good weight ⟨68,30,38029187,731349257⟩ := join_good p2937 p2938

set_option maxRecDepth 30000 in
private theorem p2940 : Good weight ⟨69,30,102300849,793082043⟩ := move_good p2713 69

set_option maxRecDepth 30000 in
private theorem p2941 : Good weight ⟨69,30,38029187,793082043⟩ := join_good p2939 p2940

set_option maxRecDepth 30000 in
private theorem p2942 : Good weight ⟨70,30,108679243,859729898⟩ := move_good p2715 70

set_option maxRecDepth 30000 in
private theorem p2943 : Good weight ⟨70,30,38029187,859729898⟩ := join_good p2941 p2942

set_option maxRecDepth 30000 in
private theorem p2944 : Good weight ⟨71,30,113744876,928538755⟩ := move_good p2717 71

set_option maxRecDepth 30000 in
private theorem p2945 : Good weight ⟨71,30,38029187,928538755⟩ := join_good p2943 p2944

set_option maxRecDepth 30000 in
private theorem p2946 : Good weight ⟨72,30,119060952,1005444140⟩ := move_good p2719 72

set_option maxRecDepth 30000 in
private theorem p2947 : Good weight ⟨72,30,38029187,1005444140⟩ := join_good p2945 p2946

set_option maxRecDepth 30000 in
private theorem p2948 : Good weight ⟨73,30,122748143,1081903520⟩ := move_good p2721 73

set_option maxRecDepth 30000 in
private theorem p2949 : Good weight ⟨73,30,38029187,1081903520⟩ := join_good p2947 p2948

set_option maxRecDepth 30000 in
private theorem p2950 : Good weight ⟨74,30,128499736,1164581795⟩ := move_good p2723 74

set_option maxRecDepth 30000 in
private theorem p2951 : Good weight ⟨74,30,38029187,1164581795⟩ := join_good p2949 p2950

set_option maxRecDepth 30000 in
private theorem p2952 : Good weight ⟨75,30,136593702,1252429282⟩ := move_good p2725 75

set_option maxRecDepth 30000 in
private theorem p2953 : Good weight ⟨75,30,38029187,1252429282⟩ := join_good p2951 p2952

set_option maxRecDepth 30000 in
private theorem p2954 : Good weight ⟨76,30,140828555,1345897367⟩ := move_good p2727 76

set_option maxRecDepth 30000 in
private theorem p2955 : Good weight ⟨76,30,38029187,1345897367⟩ := join_good p2953 p2954

set_option maxRecDepth 30000 in
private theorem p2956 : Good weight ⟨77,30,149686769,1446289106⟩ := move_good p2729 77

set_option maxRecDepth 30000 in
private theorem p2957 : Good weight ⟨77,30,38029187,1446289106⟩ := join_good p2955 p2956

set_option maxRecDepth 30000 in
private theorem p2958 : Good weight ⟨41,31,43852875,43892848⟩ := move_good p2739 41

set_option maxRecDepth 30000 in
private theorem p2959 : Good weight ⟨39,29,32055031,32091453⟩ := move_good p2624 39

set_option maxRecDepth 30000 in
private theorem p2960 : Good weight ⟨40,30,37600295,37636717⟩ := move_good p2959 40

set_option maxRecDepth 30000 in
private theorem p2961 : Good weight ⟨38,28,27375235,27393407⟩ := move_good p2622 38

set_option maxRecDepth 30000 in
private theorem p2962 : Good weight ⟨39,29,31847248,31865420⟩ := move_good p2961 39

set_option maxRecDepth 30000 in
private theorem p2963 : Good weight ⟨41,30,37628448,37646620⟩ := move_good p2962 41

set_option maxRecDepth 30000 in
private theorem p2964 : Good weight ⟨39,29,32093079,32173175⟩ := move_good p2629 39

set_option maxRecDepth 30000 in
private theorem p2965 : Good weight ⟨40,30,37638343,37718439⟩ := move_good p2964 40

set_option maxRecDepth 30000 in
private theorem p2966 : Good weight ⟨39,29,31915021,31938394⟩ := move_good p2838 39

set_option maxRecDepth 30000 in
private theorem p2967 : Good weight ⟨41,30,37696221,37719594⟩ := move_good p2966 41

set_option maxRecDepth 30000 in
private theorem p2968 : Good weight ⟨41,30,37600295,37646620⟩ := join_good p2960 p2963

set_option maxRecDepth 30000 in
private theorem p2969 : Good weight ⟨41,30,37600295,37718439⟩ := join_good p2968 p2965

set_option maxRecDepth 30000 in
private theorem p2970 : Good weight ⟨41,30,37600295,37719594⟩ := join_good p2969 p2967

set_option maxRecDepth 30000 in
private theorem p2971 : Good weight ⟨42,31,43875872,43995171⟩ := move_good p2970 42

set_option maxRecDepth 30000 in
private theorem p2972 : Good weight ⟨40,30,38180702,38244738⟩ := move_good p2771 40

set_option maxRecDepth 30000 in
private theorem p2973 : Good weight ⟨41,31,43961902,44025938⟩ := move_good p2972 41

set_option maxRecDepth 30000 in
private theorem p2974 : Good weight ⟨36,26,19702074,19715201⟩ := move_good p2162 36

set_option maxRecDepth 30000 in
private theorem p2975 : Good weight ⟨37,27,23434345,23447472⟩ := move_good p2974 37

set_option maxRecDepth 30000 in
private theorem p2976 : Good weight ⟨38,28,27711952,27725079⟩ := move_good p2975 38

set_option maxRecDepth 30000 in
private theorem p2977 : Good weight ⟨39,29,32183965,32197092⟩ := move_good p2976 39

set_option maxRecDepth 30000 in
private theorem p2978 : Good weight ⟨40,30,37729229,37742356⟩ := move_good p2977 40

set_option maxRecDepth 30000 in
private theorem p2979 : Good weight ⟨39,29,31950564,31970048⟩ := move_good p2653 39

set_option maxRecDepth 30000 in
private theorem p2980 : Good weight ⟨41,30,37731764,37751248⟩ := move_good p2979 41

set_option maxRecDepth 30000 in
private theorem p2981 : Good weight ⟨40,30,37750146,37785518⟩ := move_good p2783 40

set_option maxRecDepth 30000 in
private theorem p2982 : Good weight ⟨41,30,37729229,37751248⟩ := join_good p2978 p2980

set_option maxRecDepth 30000 in
private theorem p2983 : Good weight ⟨41,30,37729229,37785518⟩ := join_good p2982 p2981

set_option maxRecDepth 30000 in
private theorem p2984 : Good weight ⟨42,31,44004806,44061095⟩ := move_good p2983 42

set_option maxRecDepth 30000 in
private theorem p2985 : Good weight ⟨41,31,44046419,44075781⟩ := move_good p2759 41

set_option maxRecDepth 30000 in
private theorem p2986 : Good weight ⟨40,30,37793251,37812531⟩ := move_good p2732 40

set_option maxRecDepth 30000 in
private theorem p2987 : Good weight ⟨42,31,44068828,44088108⟩ := move_good p2986 42

set_option maxRecDepth 30000 in
private theorem p2988 : Good weight ⟨41,31,44075783,44118450⟩ := move_good p2762 41

set_option maxRecDepth 30000 in
private theorem p2989 : Good weight ⟨37,27,23517649,23536223⟩ := move_good p2313 37

set_option maxRecDepth 30000 in
private theorem p2990 : Good weight ⟨38,28,27795256,27813830⟩ := move_good p2989 38

set_option maxRecDepth 30000 in
private theorem p2991 : Good weight ⟨39,29,32267269,32285843⟩ := move_good p2990 39

set_option maxRecDepth 30000 in
private theorem p2992 : Good weight ⟨40,30,37812533,37831107⟩ := move_good p2991 40

set_option maxRecDepth 30000 in
private theorem p2993 : Good weight ⟨39,29,32034917,32055029⟩ := move_good p2618 39

set_option maxRecDepth 30000 in
private theorem p2994 : Good weight ⟨41,30,37816117,37836229⟩ := move_good p2993 41

set_option maxRecDepth 30000 in
private theorem p2995 : Good weight ⟨40,30,37831109,37847890⟩ := move_good p2736 40

set_option maxRecDepth 30000 in
private theorem p2996 : Good weight ⟨41,30,37836231,37872653⟩ := move_good p2959 41

set_option maxRecDepth 30000 in
private theorem p2997 : Good weight ⟨40,30,37849000,37878922⟩ := move_good p2741 40

set_option maxRecDepth 30000 in
private theorem p2998 : Good weight ⟨41,30,37874279,37954375⟩ := move_good p2964 41

set_option maxRecDepth 30000 in
private theorem p2999 : Good weight ⟨40,30,37878924,38028838⟩ := move_good p2746 40

set_option maxRecDepth 30000 in
private theorem p3000 : Good weight ⟨41,30,37812533,37836229⟩ := join_good p2992 p2994

set_option maxRecDepth 30000 in
private theorem p3001 : Good weight ⟨41,30,37812533,37847890⟩ := join_good p3000 p2995

set_option maxRecDepth 30000 in
private theorem p3002 : Good weight ⟨41,30,37812533,37872653⟩ := join_good p3001 p2996

set_option maxRecDepth 30000 in
private theorem p3003 : Good weight ⟨41,30,37812533,37878922⟩ := join_good p3002 p2997

set_option maxRecDepth 30000 in
private theorem p3004 : Good weight ⟨41,30,37812533,37954375⟩ := join_good p3003 p2998

set_option maxRecDepth 30000 in
private theorem p3005 : Good weight ⟨41,30,37812533,38028838⟩ := join_good p3004 p2999

set_option maxRecDepth 30000 in
private theorem p3006 : Good weight ⟨42,31,44088110,44304415⟩ := move_good p3005 42

set_option maxRecDepth 30000 in
private theorem p3007 : Good weight ⟨41,31,44274492,44327633⟩ := move_good p2786 41

set_option maxRecDepth 30000 in
private theorem p3008 : Good weight ⟨42,31,44304764,44540351⟩ := move_good p2753 42

set_option maxRecDepth 30000 in
private theorem p3009 : Good weight ⟨42,31,43852875,43995171⟩ := join_good p2958 p2971

set_option maxRecDepth 30000 in
private theorem p3010 : Good weight ⟨42,31,43852875,44025938⟩ := join_good p3009 p2973

set_option maxRecDepth 30000 in
private theorem p3011 : Good weight ⟨42,31,43852875,44061095⟩ := join_good p3010 p2984

set_option maxRecDepth 30000 in
private theorem p3012 : Good weight ⟨42,31,43852875,44075781⟩ := join_good p3011 p2985

set_option maxRecDepth 30000 in
private theorem p3013 : Good weight ⟨42,31,43852875,44088108⟩ := join_good p3012 p2987

set_option maxRecDepth 30000 in
private theorem p3014 : Good weight ⟨42,31,43852875,44118450⟩ := join_good p3013 p2988

set_option maxRecDepth 30000 in
private theorem p3015 : Good weight ⟨42,31,43852875,44304415⟩ := join_good p3014 p3006

set_option maxRecDepth 30000 in
private theorem p3016 : Good weight ⟨42,31,43852875,44327633⟩ := join_good p3015 p3007

set_option maxRecDepth 30000 in
private theorem p3017 : Good weight ⟨42,31,43852875,44540351⟩ := join_good p3016 p3008

set_option maxRecDepth 30000 in
private theorem p3018 : Good weight ⟨43,31,44346863,44563168⟩ := move_good p3005 43

set_option maxRecDepth 30000 in
private theorem p3019 : Good weight ⟨42,31,44540796,44768867⟩ := move_good p2782 42

set_option maxRecDepth 30000 in
private theorem p3020 : Good weight ⟨43,31,44563517,57440487⟩ := move_good p2887 43

set_option maxRecDepth 30000 in
private theorem p3021 : Good weight ⟨43,31,43852875,44563168⟩ := join_good p3017 p3018

set_option maxRecDepth 30000 in
private theorem p3022 : Good weight ⟨43,31,43852875,44768867⟩ := join_good p3021 p3019

set_option maxRecDepth 30000 in
private theorem p3023 : Good weight ⟨43,31,43852875,57440487⟩ := join_good p3022 p3020

set_option maxRecDepth 30000 in
private theorem p3024 : Good weight ⟨44,31,46288018,65738422⟩ := move_good p2889 44

set_option maxRecDepth 30000 in
private theorem p3025 : Good weight ⟨44,31,43852875,65738422⟩ := join_good p3023 p3024

set_option maxRecDepth 30000 in
private theorem p3026 : Good weight ⟨45,31,48333243,75930027⟩ := move_good p2891 45

set_option maxRecDepth 30000 in
private theorem p3027 : Good weight ⟨45,31,43852875,75930027⟩ := join_good p3025 p3026

set_option maxRecDepth 30000 in
private theorem p3028 : Good weight ⟨46,31,49092678,86711001⟩ := move_good p2893 46

set_option maxRecDepth 30000 in
private theorem p3029 : Good weight ⟨46,31,43852875,86711001⟩ := join_good p3027 p3028

set_option maxRecDepth 30000 in
private theorem p3030 : Good weight ⟨47,31,49487764,97931899⟩ := move_good p2895 47

set_option maxRecDepth 30000 in
private theorem p3031 : Good weight ⟨47,31,43852875,97931899⟩ := join_good p3029 p3030

set_option maxRecDepth 30000 in
private theorem p3032 : Good weight ⟨48,31,50309585,109662028⟩ := move_good p2897 48

set_option maxRecDepth 30000 in
private theorem p3033 : Good weight ⟨48,31,43852875,109662028⟩ := join_good p3031 p3032

set_option maxRecDepth 30000 in
private theorem p3034 : Good weight ⟨49,31,51624223,122716502⟩ := move_good p2899 49

set_option maxRecDepth 30000 in
private theorem p3035 : Good weight ⟨49,31,43852875,122716502⟩ := join_good p3033 p3034

set_option maxRecDepth 30000 in
private theorem p3036 : Good weight ⟨50,31,52085031,135977712⟩ := move_good p2901 50

set_option maxRecDepth 30000 in
private theorem p3037 : Good weight ⟨50,31,43852875,135977712⟩ := join_good p3035 p3036

set_option maxRecDepth 30000 in
private theorem p3038 : Good weight ⟨51,31,54567212,151446213⟩ := move_good p2903 51

set_option maxRecDepth 30000 in
private theorem p3039 : Good weight ⟨51,31,43852875,151446213⟩ := join_good p3037 p3038

set_option maxRecDepth 30000 in
private theorem p3040 : Good weight ⟨52,31,56206147,167947981⟩ := move_good p2905 52

set_option maxRecDepth 30000 in
private theorem p3041 : Good weight ⟨52,31,43852875,167947981⟩ := join_good p3039 p3040

set_option maxRecDepth 30000 in
private theorem p3042 : Good weight ⟨53,31,57963981,185846981⟩ := move_good p2907 53

set_option maxRecDepth 30000 in
private theorem p3043 : Good weight ⟨53,31,43852875,185846981⟩ := join_good p3041 p3042

set_option maxRecDepth 30000 in
private theorem p3044 : Good weight ⟨54,31,59846330,205599814⟩ := move_good p2909 54

set_option maxRecDepth 30000 in
private theorem p3045 : Good weight ⟨54,31,43852875,205599814⟩ := join_good p3043 p3044

set_option maxRecDepth 30000 in
private theorem p3046 : Good weight ⟨55,31,60502439,225520594⟩ := move_good p2911 55

set_option maxRecDepth 30000 in
private theorem p3047 : Good weight ⟨55,31,43852875,225520594⟩ := join_good p3045 p3046

set_option maxRecDepth 30000 in
private theorem p3048 : Good weight ⟨56,31,62559768,246981098⟩ := move_good p2913 56

set_option maxRecDepth 30000 in
private theorem p3049 : Good weight ⟨56,31,43852875,246981098⟩ := join_good p3047 p3048

set_option maxRecDepth 30000 in
private theorem p3050 : Good weight ⟨57,31,64007685,269748702⟩ := move_good p2915 57

set_option maxRecDepth 30000 in
private theorem p3051 : Good weight ⟨57,31,43852875,269748702⟩ := join_good p3049 p3050

set_option maxRecDepth 30000 in
private theorem p3052 : Good weight ⟨58,31,64755220,292296881⟩ := move_good p2917 58

set_option maxRecDepth 30000 in
private theorem p3053 : Good weight ⟨58,31,43852875,292296881⟩ := join_good p3051 p3052

set_option maxRecDepth 30000 in
private theorem p3054 : Good weight ⟨59,31,68737732,319272256⟩ := move_good p2919 59

set_option maxRecDepth 30000 in
private theorem p3055 : Good weight ⟨59,31,43852875,319272256⟩ := join_good p3053 p3054

set_option maxRecDepth 30000 in
private theorem p3056 : Good weight ⟨60,31,75041162,350925149⟩ := move_good p2921 60

set_option maxRecDepth 30000 in
private theorem p3057 : Good weight ⟨60,31,43852875,350925149⟩ := join_good p3055 p3056

set_option maxRecDepth 30000 in
private theorem p3058 : Good weight ⟨61,31,77008153,384966879⟩ := move_good p2923 61

set_option maxRecDepth 30000 in
private theorem p3059 : Good weight ⟨61,31,43852875,384966879⟩ := join_good p3057 p3058

set_option maxRecDepth 30000 in
private theorem p3060 : Good weight ⟨62,31,78020541,419134545⟩ := move_good p2925 62

set_option maxRecDepth 30000 in
private theorem p3061 : Good weight ⟨62,31,43852875,419134545⟩ := join_good p3059 p3060

set_option maxRecDepth 30000 in
private theorem p3062 : Good weight ⟨63,31,80104350,476315621⟩ := move_good p2927 63

set_option maxRecDepth 30000 in
private theorem p3063 : Good weight ⟨63,31,43852875,476315621⟩ := join_good p3061 p3062

set_option maxRecDepth 30000 in
private theorem p3064 : Good weight ⟨64,31,88044240,522296748⟩ := move_good p2929 64

set_option maxRecDepth 30000 in
private theorem p3065 : Good weight ⟨64,31,43852875,522296748⟩ := join_good p3063 p3064

set_option maxRecDepth 30000 in
private theorem p3066 : Good weight ⟨65,31,91770511,570961342⟩ := move_good p2931 65

set_option maxRecDepth 30000 in
private theorem p3067 : Good weight ⟨65,31,43852875,570961342⟩ := join_good p3065 p3066

set_option maxRecDepth 30000 in
private theorem p3068 : Good weight ⟨66,31,98438884,624938199⟩ := move_good p2933 66

set_option maxRecDepth 30000 in
private theorem p3069 : Good weight ⟨66,31,43852875,624938199⟩ := join_good p3067 p3068

set_option maxRecDepth 30000 in
private theorem p3070 : Good weight ⟨67,31,99843702,681351855⟩ := move_good p2935 67

set_option maxRecDepth 30000 in
private theorem p3071 : Good weight ⟨67,31,43852875,681351855⟩ := join_good p3069 p3070

set_option maxRecDepth 30000 in
private theorem p3072 : Good weight ⟨68,31,102726699,739401596⟩ := move_good p2937 68

set_option maxRecDepth 30000 in
private theorem p3073 : Good weight ⟨68,31,43852875,739401596⟩ := join_good p3071 p3072

set_option maxRecDepth 30000 in
private theorem p3074 : Good weight ⟨69,31,107238821,800558891⟩ := move_good p2939 69

set_option maxRecDepth 30000 in
private theorem p3075 : Good weight ⟨69,31,43852875,800558891⟩ := join_good p3073 p3074

set_option maxRecDepth 30000 in
private theorem p3076 : Good weight ⟨70,31,113617215,868670071⟩ := move_good p2941 70

set_option maxRecDepth 30000 in
private theorem p3077 : Good weight ⟨70,31,43852875,868670071⟩ := join_good p3075 p3076

set_option maxRecDepth 30000 in
private theorem p3078 : Good weight ⟨71,31,118682848,940383559⟩ := move_good p2943 71

set_option maxRecDepth 30000 in
private theorem p3079 : Good weight ⟨71,31,43852875,940383559⟩ := join_good p3077 p3078

set_option maxRecDepth 30000 in
private theorem p3080 : Good weight ⟨72,31,123998924,1014508492⟩ := move_good p2945 72

set_option maxRecDepth 30000 in
private theorem p3081 : Good weight ⟨72,31,43852875,1014508492⟩ := join_good p3079 p3080

set_option maxRecDepth 30000 in
private theorem p3082 : Good weight ⟨73,31,127686115,1095101068⟩ := move_good p2947 73

set_option maxRecDepth 30000 in
private theorem p3083 : Good weight ⟨73,31,43852875,1095101068⟩ := join_good p3081 p3082

set_option maxRecDepth 30000 in
private theorem p3084 : Good weight ⟨74,31,133437708,1177312041⟩ := move_good p2949 74

set_option maxRecDepth 30000 in
private theorem p3085 : Good weight ⟨74,31,43852875,1177312041⟩ := join_good p3083 p3084

set_option maxRecDepth 30000 in
private theorem p3086 : Good weight ⟨75,31,141531674,1268084282⟩ := move_good p2951 75

set_option maxRecDepth 30000 in
private theorem p3087 : Good weight ⟨75,31,43852875,1268084282⟩ := join_good p3085 p3086

set_option maxRecDepth 30000 in
private theorem p3088 : Good weight ⟨76,31,145766527,1360166622⟩ := move_good p2953 76

set_option maxRecDepth 30000 in
private theorem p3089 : Good weight ⟨76,31,43852875,1360166622⟩ := join_good p3087 p3088

set_option maxRecDepth 30000 in
private theorem p3090 : Good weight ⟨77,31,154624741,1462492921⟩ := move_good p2955 77

set_option maxRecDepth 30000 in
private theorem p3091 : Good weight ⟨77,31,43852875,1462492921⟩ := join_good p3089 p3090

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
theorem coverage : OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro k q first last lower upper
  interval_cases k
  · exact primeSums (n:=81) (by decide) (p1471 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=80) (by decide) (p1612 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=80) (by decide) (p1729 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=79) (by decide) (p1902 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=79) (by decide) (p2041 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=78) (by decide) (p2133 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=78) (by decide) (p2298 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=78) (by decide) (p2410 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=78) (by decide) (p2605 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=77) (by decide) (p2731 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=77) (by decide) (p2957 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=77) (by decide) (p3091 q lower (le_trans upper (by decide)))

end NoeScalarCardinality

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H1_R1.H3 := NoeScalarCardinality.coverage
