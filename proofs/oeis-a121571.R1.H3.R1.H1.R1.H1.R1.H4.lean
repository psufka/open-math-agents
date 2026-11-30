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
  (1467814,[1467815,2694898,3778834,4458198,5046357,5592522,6061484,6495069,6863941,7125367,7323110,4648884,5189446,5739715,5977394],[(11,1796974,3854249)]),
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
  (39991354,[0,0,0,57921726,111663050,161678103,203753266,220000001,220000001,220000001,220000001],[(11,1796974,202931593)])]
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
private theorem p2 : Good weight ⟨31,12,3352395,5409670⟩ := move_good p0 31

set_option maxRecDepth 30000 in
private theorem p3 : Good weight ⟨31,20,5699003,7756278⟩ := move_good p1 31

set_option maxRecDepth 30000 in
private theorem p4 : Good weight ⟨32,12,3850659,5907934⟩ := move_good p0 32

set_option maxRecDepth 30000 in
private theorem p5 : Good weight ⟨32,13,5406080,7463355⟩ := move_good p2 32

set_option maxRecDepth 30000 in
private theorem p6 : Good weight ⟨32,20,6197267,8254542⟩ := move_good p1 32

set_option maxRecDepth 30000 in
private theorem p7 : Good weight ⟨32,21,7752688,9809963⟩ := move_good p3 32

set_option maxRecDepth 30000 in
private theorem p8 : Good weight ⟨32,12,3352395,5907934⟩ := join_good p2 p4

set_option maxRecDepth 30000 in
private theorem p9 : Good weight ⟨32,20,5699003,8254542⟩ := join_good p3 p6

set_option maxRecDepth 30000 in
private theorem p10 : Good weight ⟨33,12,3963164,6020439⟩ := move_good p0 33

set_option maxRecDepth 30000 in
private theorem p11 : Good weight ⟨33,13,5518585,8074124⟩ := move_good p8 33

set_option maxRecDepth 30000 in
private theorem p12 : Good weight ⟨33,14,7572270,9629545⟩ := move_good p5 33

set_option maxRecDepth 30000 in
private theorem p13 : Good weight ⟨33,20,6309772,8367047⟩ := move_good p1 33

set_option maxRecDepth 30000 in
private theorem p14 : Good weight ⟨33,21,7865193,10420732⟩ := move_good p9 33

set_option maxRecDepth 30000 in
private theorem p15 : Good weight ⟨33,22,9918878,11976153⟩ := move_good p7 33

set_option maxRecDepth 30000 in
private theorem p16 : Good weight ⟨33,12,3352395,6020439⟩ := join_good p8 p10

set_option maxRecDepth 30000 in
private theorem p17 : Good weight ⟨33,13,5406080,8074124⟩ := join_good p5 p11

set_option maxRecDepth 30000 in
private theorem p18 : Good weight ⟨33,20,5699003,8367047⟩ := join_good p9 p13

set_option maxRecDepth 30000 in
private theorem p19 : Good weight ⟨33,21,7752688,10420732⟩ := join_good p7 p14

set_option maxRecDepth 30000 in
private theorem p20 : Good weight ⟨34,12,4328529,6385804⟩ := move_good p0 34

set_option maxRecDepth 30000 in
private theorem p21 : Good weight ⟨34,13,5883950,8551994⟩ := move_good p16 34

set_option maxRecDepth 30000 in
private theorem p22 : Good weight ⟨34,14,7937635,10605679⟩ := move_good p17 34

set_option maxRecDepth 30000 in
private theorem p23 : Good weight ⟨34,15,10103825,12161100⟩ := move_good p12 34

set_option maxRecDepth 30000 in
private theorem p24 : Good weight ⟨34,20,6675137,8732412⟩ := move_good p1 34

set_option maxRecDepth 30000 in
private theorem p25 : Good weight ⟨34,21,8230558,10898602⟩ := move_good p18 34

set_option maxRecDepth 30000 in
private theorem p26 : Good weight ⟨34,22,10284243,12952287⟩ := move_good p19 34

set_option maxRecDepth 30000 in
private theorem p27 : Good weight ⟨34,23,12450433,14507708⟩ := move_good p15 34

set_option maxRecDepth 30000 in
private theorem p28 : Good weight ⟨34,12,3352395,6385804⟩ := join_good p16 p20

set_option maxRecDepth 30000 in
private theorem p29 : Good weight ⟨34,13,5406080,8551994⟩ := join_good p17 p21

set_option maxRecDepth 30000 in
private theorem p30 : Good weight ⟨34,14,7572270,10605679⟩ := join_good p12 p22

set_option maxRecDepth 30000 in
private theorem p31 : Good weight ⟨34,20,5699003,8732412⟩ := join_good p18 p24

set_option maxRecDepth 30000 in
private theorem p32 : Good weight ⟨34,21,7752688,10898602⟩ := join_good p19 p25

set_option maxRecDepth 30000 in
private theorem p33 : Good weight ⟨34,22,9918878,12952287⟩ := join_good p15 p26

set_option maxRecDepth 30000 in
private theorem p34 : Good weight ⟨35,12,4738273,6795548⟩ := move_good p0 35

set_option maxRecDepth 30000 in
private theorem p35 : Good weight ⟨35,13,6293694,9327103⟩ := move_good p28 35

set_option maxRecDepth 30000 in
private theorem p36 : Good weight ⟨35,14,8347379,11493293⟩ := move_good p29 35

set_option maxRecDepth 30000 in
private theorem p37 : Good weight ⟨35,15,10513569,13546978⟩ := move_good p30 35

set_option maxRecDepth 30000 in
private theorem p38 : Good weight ⟨35,16,13045124,15102399⟩ := move_good p23 35

set_option maxRecDepth 30000 in
private theorem p39 : Good weight ⟨35,20,7084881,9142156⟩ := move_good p1 35

set_option maxRecDepth 30000 in
private theorem p40 : Good weight ⟨35,21,8640302,11673711⟩ := move_good p31 35

set_option maxRecDepth 30000 in
private theorem p41 : Good weight ⟨35,22,10693987,13839901⟩ := move_good p32 35

set_option maxRecDepth 30000 in
private theorem p42 : Good weight ⟨35,23,12860177,15893586⟩ := move_good p33 35

set_option maxRecDepth 30000 in
private theorem p43 : Good weight ⟨35,24,15391732,17449007⟩ := move_good p27 35

set_option maxRecDepth 30000 in
private theorem p44 : Good weight ⟨35,12,3352395,6795548⟩ := join_good p28 p34

set_option maxRecDepth 30000 in
private theorem p45 : Good weight ⟨35,13,5406080,9327103⟩ := join_good p29 p35

set_option maxRecDepth 30000 in
private theorem p46 : Good weight ⟨35,14,7572270,11493293⟩ := join_good p30 p36

set_option maxRecDepth 30000 in
private theorem p47 : Good weight ⟨35,15,10103825,13546978⟩ := join_good p23 p37

set_option maxRecDepth 30000 in
private theorem p48 : Good weight ⟨35,20,5699003,9142156⟩ := join_good p31 p39

set_option maxRecDepth 30000 in
private theorem p49 : Good weight ⟨35,21,7752688,11673711⟩ := join_good p32 p40

set_option maxRecDepth 30000 in
private theorem p50 : Good weight ⟨35,22,9918878,13839901⟩ := join_good p33 p41

set_option maxRecDepth 30000 in
private theorem p51 : Good weight ⟨35,23,12450433,15893586⟩ := join_good p27 p42

set_option maxRecDepth 30000 in
private theorem p52 : Good weight ⟨36,12,5037792,7095067⟩ := move_good p0 36

set_option maxRecDepth 30000 in
private theorem p53 : Good weight ⟨36,13,6593213,10036366⟩ := move_good p44 36

set_option maxRecDepth 30000 in
private theorem p54 : Good weight ⟨36,14,8646898,12567921⟩ := move_good p45 36

set_option maxRecDepth 30000 in
private theorem p55 : Good weight ⟨36,15,10813088,14734111⟩ := move_good p46 36

set_option maxRecDepth 30000 in
private theorem p56 : Good weight ⟨36,16,13344643,16787796⟩ := move_good p47 36

set_option maxRecDepth 30000 in
private theorem p57 : Good weight ⟨36,17,16285942,18343217⟩ := move_good p38 36

set_option maxRecDepth 30000 in
private theorem p58 : Good weight ⟨36,20,7384400,9441675⟩ := move_good p1 36

set_option maxRecDepth 30000 in
private theorem p59 : Good weight ⟨36,21,8939821,12382974⟩ := move_good p48 36

set_option maxRecDepth 30000 in
private theorem p60 : Good weight ⟨36,22,10993506,14914529⟩ := move_good p49 36

set_option maxRecDepth 30000 in
private theorem p61 : Good weight ⟨36,23,13159696,17080719⟩ := move_good p50 36

set_option maxRecDepth 30000 in
private theorem p62 : Good weight ⟨36,24,15691251,19134404⟩ := move_good p51 36

set_option maxRecDepth 30000 in
private theorem p63 : Good weight ⟨36,25,18632550,20689825⟩ := move_good p43 36

set_option maxRecDepth 30000 in
private theorem p64 : Good weight ⟨36,12,3352395,7095067⟩ := join_good p44 p52

set_option maxRecDepth 30000 in
private theorem p65 : Good weight ⟨36,13,5406080,10036366⟩ := join_good p45 p53

set_option maxRecDepth 30000 in
private theorem p66 : Good weight ⟨36,14,7572270,12567921⟩ := join_good p46 p54

set_option maxRecDepth 30000 in
private theorem p67 : Good weight ⟨36,15,10103825,14734111⟩ := join_good p47 p55

set_option maxRecDepth 30000 in
private theorem p68 : Good weight ⟨36,16,13045124,16787796⟩ := join_good p38 p56

set_option maxRecDepth 30000 in
private theorem p69 : Good weight ⟨36,20,5699003,9441675⟩ := join_good p48 p58

set_option maxRecDepth 30000 in
private theorem p70 : Good weight ⟨36,21,7752688,12382974⟩ := join_good p49 p59

set_option maxRecDepth 30000 in
private theorem p71 : Good weight ⟨36,22,9918878,14914529⟩ := join_good p50 p60

set_option maxRecDepth 30000 in
private theorem p72 : Good weight ⟨36,23,12450433,17080719⟩ := join_good p51 p61

set_option maxRecDepth 30000 in
private theorem p73 : Good weight ⟨36,24,15391732,19134404⟩ := join_good p43 p62

set_option maxRecDepth 30000 in
private theorem p74 : Good weight ⟨37,12,5529245,7586520⟩ := move_good p0 37

set_option maxRecDepth 30000 in
private theorem p75 : Good weight ⟨37,13,7084666,10827338⟩ := move_good p64 37

set_option maxRecDepth 30000 in
private theorem p76 : Good weight ⟨37,14,9138351,13768637⟩ := move_good p65 37

set_option maxRecDepth 30000 in
private theorem p77 : Good weight ⟨37,15,11304541,16300192⟩ := move_good p66 37

set_option maxRecDepth 30000 in
private theorem p78 : Good weight ⟨37,16,13836096,18466382⟩ := move_good p67 37

set_option maxRecDepth 30000 in
private theorem p79 : Good weight ⟨37,17,16777395,20520067⟩ := move_good p68 37

set_option maxRecDepth 30000 in
private theorem p80 : Good weight ⟨37,18,20018213,22075488⟩ := move_good p57 37

set_option maxRecDepth 30000 in
private theorem p81 : Good weight ⟨37,20,7875853,9933128⟩ := move_good p1 37

set_option maxRecDepth 30000 in
private theorem p82 : Good weight ⟨37,21,9431274,13173946⟩ := move_good p69 37

set_option maxRecDepth 30000 in
private theorem p83 : Good weight ⟨37,22,11484959,16115245⟩ := move_good p70 37

set_option maxRecDepth 30000 in
private theorem p84 : Good weight ⟨37,23,13651149,18646800⟩ := move_good p71 37

set_option maxRecDepth 30000 in
private theorem p85 : Good weight ⟨37,24,16182704,20812990⟩ := move_good p72 37

set_option maxRecDepth 30000 in
private theorem p86 : Good weight ⟨37,25,19124003,22866675⟩ := move_good p73 37

set_option maxRecDepth 30000 in
private theorem p87 : Good weight ⟨37,26,22364821,24422096⟩ := move_good p63 37

set_option maxRecDepth 30000 in
private theorem p88 : Good weight ⟨37,12,3352395,7586520⟩ := join_good p64 p74

set_option maxRecDepth 30000 in
private theorem p89 : Good weight ⟨37,13,5406080,10827338⟩ := join_good p65 p75

set_option maxRecDepth 30000 in
private theorem p90 : Good weight ⟨37,14,7572270,13768637⟩ := join_good p66 p76

set_option maxRecDepth 30000 in
private theorem p91 : Good weight ⟨37,15,10103825,16300192⟩ := join_good p67 p77

set_option maxRecDepth 30000 in
private theorem p92 : Good weight ⟨37,16,13045124,18466382⟩ := join_good p68 p78

set_option maxRecDepth 30000 in
private theorem p93 : Good weight ⟨37,17,16285942,20520067⟩ := join_good p57 p79

set_option maxRecDepth 30000 in
private theorem p94 : Good weight ⟨37,20,5699003,9933128⟩ := join_good p69 p81

set_option maxRecDepth 30000 in
private theorem p95 : Good weight ⟨37,21,7752688,13173946⟩ := join_good p70 p82

set_option maxRecDepth 30000 in
private theorem p96 : Good weight ⟨37,22,9918878,16115245⟩ := join_good p71 p83

set_option maxRecDepth 30000 in
private theorem p97 : Good weight ⟨37,23,12450433,18646800⟩ := join_good p72 p84

set_option maxRecDepth 30000 in
private theorem p98 : Good weight ⟨37,24,15391732,20812990⟩ := join_good p73 p85

set_option maxRecDepth 30000 in
private theorem p99 : Good weight ⟨37,25,18632550,22866675⟩ := join_good p63 p86

set_option maxRecDepth 30000 in
private theorem p100 : Good weight ⟨38,12,6074581,8131856⟩ := move_good p0 38

set_option maxRecDepth 30000 in
private theorem p101 : Good weight ⟨38,13,7630002,11864127⟩ := move_good p88 38

set_option maxRecDepth 30000 in
private theorem p102 : Good weight ⟨38,14,9683687,15104945⟩ := move_good p89 38

set_option maxRecDepth 30000 in
private theorem p103 : Good weight ⟨38,15,11849877,18046244⟩ := move_good p90 38

set_option maxRecDepth 30000 in
private theorem p104 : Good weight ⟨38,16,14381432,20577799⟩ := move_good p91 38

set_option maxRecDepth 30000 in
private theorem p105 : Good weight ⟨38,17,17322731,22743989⟩ := move_good p92 38

set_option maxRecDepth 30000 in
private theorem p106 : Good weight ⟨38,18,20563549,24797674⟩ := move_good p93 38

set_option maxRecDepth 30000 in
private theorem p107 : Good weight ⟨38,19,24295820,26353095⟩ := move_good p80 38

set_option maxRecDepth 30000 in
private theorem p108 : Good weight ⟨38,20,8421189,10478464⟩ := move_good p1 38

set_option maxRecDepth 30000 in
private theorem p109 : Good weight ⟨38,21,9976610,14210735⟩ := move_good p94 38

set_option maxRecDepth 30000 in
private theorem p110 : Good weight ⟨38,22,12030295,17451553⟩ := move_good p95 38

set_option maxRecDepth 30000 in
private theorem p111 : Good weight ⟨38,23,14196485,20392852⟩ := move_good p96 38

set_option maxRecDepth 30000 in
private theorem p112 : Good weight ⟨38,24,16728040,22924407⟩ := move_good p97 38

set_option maxRecDepth 30000 in
private theorem p113 : Good weight ⟨38,25,19669339,25090597⟩ := move_good p98 38

set_option maxRecDepth 30000 in
private theorem p114 : Good weight ⟨38,26,22910157,27144282⟩ := move_good p99 38

set_option maxRecDepth 30000 in
private theorem p115 : Good weight ⟨38,27,26642428,28699703⟩ := move_good p87 38

set_option maxRecDepth 30000 in
private theorem p116 : Good weight ⟨38,12,3352395,8131856⟩ := join_good p88 p100

set_option maxRecDepth 30000 in
private theorem p117 : Good weight ⟨38,13,5406080,11864127⟩ := join_good p89 p101

set_option maxRecDepth 30000 in
private theorem p118 : Good weight ⟨38,14,7572270,15104945⟩ := join_good p90 p102

set_option maxRecDepth 30000 in
private theorem p119 : Good weight ⟨38,15,10103825,18046244⟩ := join_good p91 p103

set_option maxRecDepth 30000 in
private theorem p120 : Good weight ⟨38,16,13045124,20577799⟩ := join_good p92 p104

set_option maxRecDepth 30000 in
private theorem p121 : Good weight ⟨38,17,16285942,22743989⟩ := join_good p93 p105

set_option maxRecDepth 30000 in
private theorem p122 : Good weight ⟨38,18,20018213,24797674⟩ := join_good p80 p106

set_option maxRecDepth 30000 in
private theorem p123 : Good weight ⟨38,20,5699003,10478464⟩ := join_good p94 p108

set_option maxRecDepth 30000 in
private theorem p124 : Good weight ⟨38,21,7752688,14210735⟩ := join_good p95 p109

set_option maxRecDepth 30000 in
private theorem p125 : Good weight ⟨38,22,9918878,17451553⟩ := join_good p96 p110

set_option maxRecDepth 30000 in
private theorem p126 : Good weight ⟨38,23,12450433,20392852⟩ := join_good p97 p111

set_option maxRecDepth 30000 in
private theorem p127 : Good weight ⟨38,24,15391732,22924407⟩ := join_good p98 p112

set_option maxRecDepth 30000 in
private theorem p128 : Good weight ⟨38,25,18632550,25090597⟩ := join_good p99 p113

set_option maxRecDepth 30000 in
private theorem p129 : Good weight ⟨38,26,22364821,27144282⟩ := join_good p87 p114

set_option maxRecDepth 30000 in
private theorem p130 : Good weight ⟨39,12,6268987,8326262⟩ := move_good p0 39

set_option maxRecDepth 30000 in
private theorem p131 : Good weight ⟨39,13,7824408,12603869⟩ := move_good p116 39

set_option maxRecDepth 30000 in
private theorem p132 : Good weight ⟨39,14,9878093,16336140⟩ := move_good p117 39

set_option maxRecDepth 30000 in
private theorem p133 : Good weight ⟨39,15,12044283,19576958⟩ := move_good p118 39

set_option maxRecDepth 30000 in
private theorem p134 : Good weight ⟨39,16,14575838,22518257⟩ := move_good p119 39

set_option maxRecDepth 30000 in
private theorem p135 : Good weight ⟨39,17,17517137,25049812⟩ := move_good p120 39

set_option maxRecDepth 30000 in
private theorem p136 : Good weight ⟨39,18,20757955,27216002⟩ := move_good p121 39

set_option maxRecDepth 30000 in
private theorem p137 : Good weight ⟨39,19,24490226,29269687⟩ := move_good p122 39

set_option maxRecDepth 30000 in
private theorem p138 : Good weight ⟨39,20,28767833,30825108⟩ := move_good p107 39

set_option maxRecDepth 30000 in
private theorem p139 : Good weight ⟨39,20,8615595,10672870⟩ := move_good p1 39

set_option maxRecDepth 30000 in
private theorem p140 : Good weight ⟨39,21,10171016,14950477⟩ := move_good p123 39

set_option maxRecDepth 30000 in
private theorem p141 : Good weight ⟨39,22,12224701,18682748⟩ := move_good p124 39

set_option maxRecDepth 30000 in
private theorem p142 : Good weight ⟨39,23,14390891,21923566⟩ := move_good p125 39

set_option maxRecDepth 30000 in
private theorem p143 : Good weight ⟨39,24,16922446,24864865⟩ := move_good p126 39

set_option maxRecDepth 30000 in
private theorem p144 : Good weight ⟨39,25,19863745,27396420⟩ := move_good p127 39

set_option maxRecDepth 30000 in
private theorem p145 : Good weight ⟨39,26,23104563,29562610⟩ := move_good p128 39

set_option maxRecDepth 30000 in
private theorem p146 : Good weight ⟨39,27,26836834,31616295⟩ := move_good p129 39

set_option maxRecDepth 30000 in
private theorem p147 : Good weight ⟨39,28,31114441,33171716⟩ := move_good p115 39

set_option maxRecDepth 30000 in
private theorem p148 : Good weight ⟨39,12,3352395,8326262⟩ := join_good p116 p130

set_option maxRecDepth 30000 in
private theorem p149 : Good weight ⟨39,13,5406080,12603869⟩ := join_good p117 p131

set_option maxRecDepth 30000 in
private theorem p150 : Good weight ⟨39,14,7572270,16336140⟩ := join_good p118 p132

set_option maxRecDepth 30000 in
private theorem p151 : Good weight ⟨39,15,10103825,19576958⟩ := join_good p119 p133

set_option maxRecDepth 30000 in
private theorem p152 : Good weight ⟨39,16,13045124,22518257⟩ := join_good p120 p134

set_option maxRecDepth 30000 in
private theorem p153 : Good weight ⟨39,17,16285942,25049812⟩ := join_good p121 p135

set_option maxRecDepth 30000 in
private theorem p154 : Good weight ⟨39,18,20018213,27216002⟩ := join_good p122 p136

set_option maxRecDepth 30000 in
private theorem p155 : Good weight ⟨39,19,24295820,29269687⟩ := join_good p107 p137

set_option maxRecDepth 30000 in
private theorem p156 : Good weight ⟨39,20,5699003,10672870⟩ := join_good p123 p139

set_option maxRecDepth 30000 in
private theorem p157 : Good weight ⟨39,21,7752688,14950477⟩ := join_good p124 p140

set_option maxRecDepth 30000 in
private theorem p158 : Good weight ⟨39,22,9918878,18682748⟩ := join_good p125 p141

set_option maxRecDepth 30000 in
private theorem p159 : Good weight ⟨39,23,12450433,21923566⟩ := join_good p126 p142

set_option maxRecDepth 30000 in
private theorem p160 : Good weight ⟨39,24,15391732,24864865⟩ := join_good p127 p143

set_option maxRecDepth 30000 in
private theorem p161 : Good weight ⟨39,25,18632550,27396420⟩ := join_good p128 p144

set_option maxRecDepth 30000 in
private theorem p162 : Good weight ⟨39,26,22364821,29562610⟩ := join_good p129 p145

set_option maxRecDepth 30000 in
private theorem p163 : Good weight ⟨39,27,26642428,31616295⟩ := join_good p115 p146

set_option maxRecDepth 30000 in
private theorem p164 : Good weight ⟨40,12,7342238,9399513⟩ := move_good p0 40

set_option maxRecDepth 30000 in
private theorem p165 : Good weight ⟨40,13,8897659,13871526⟩ := move_good p148 40

set_option maxRecDepth 30000 in
private theorem p166 : Good weight ⟨40,14,10951344,18149133⟩ := move_good p149 40

set_option maxRecDepth 30000 in
private theorem p167 : Good weight ⟨40,15,13117534,21881404⟩ := move_good p150 40

set_option maxRecDepth 30000 in
private theorem p168 : Good weight ⟨40,16,15649089,25122222⟩ := move_good p151 40

set_option maxRecDepth 30000 in
private theorem p169 : Good weight ⟨40,17,18590388,28063521⟩ := move_good p152 40

set_option maxRecDepth 30000 in
private theorem p170 : Good weight ⟨40,18,21831206,30595076⟩ := move_good p153 40

set_option maxRecDepth 30000 in
private theorem p171 : Good weight ⟨40,19,25563477,32761266⟩ := move_good p154 40

set_option maxRecDepth 30000 in
private theorem p172 : Good weight ⟨40,20,29841084,34814951⟩ := move_good p155 40

set_option maxRecDepth 30000 in
private theorem p173 : Good weight ⟨40,20,9688846,11746121⟩ := move_good p1 40

set_option maxRecDepth 30000 in
private theorem p174 : Good weight ⟨40,21,11244267,16218134⟩ := move_good p156 40

set_option maxRecDepth 30000 in
private theorem p175 : Good weight ⟨40,21,34313097,36370372⟩ := move_good p138 40

set_option maxRecDepth 30000 in
private theorem p176 : Good weight ⟨40,22,13297952,20495741⟩ := move_good p157 40

set_option maxRecDepth 30000 in
private theorem p177 : Good weight ⟨40,23,15464142,24228012⟩ := move_good p158 40

set_option maxRecDepth 30000 in
private theorem p178 : Good weight ⟨40,24,17995697,27468830⟩ := move_good p159 40

set_option maxRecDepth 30000 in
private theorem p179 : Good weight ⟨40,25,20936996,30410129⟩ := move_good p160 40

set_option maxRecDepth 30000 in
private theorem p180 : Good weight ⟨40,26,24177814,32941684⟩ := move_good p161 40

set_option maxRecDepth 30000 in
private theorem p181 : Good weight ⟨40,27,27910085,35107874⟩ := move_good p162 40

set_option maxRecDepth 30000 in
private theorem p182 : Good weight ⟨40,28,32187692,37161559⟩ := move_good p163 40

set_option maxRecDepth 30000 in
private theorem p183 : Good weight ⟨40,29,36659705,38716980⟩ := move_good p147 40

set_option maxRecDepth 30000 in
private theorem p184 : Good weight ⟨40,12,3352395,9399513⟩ := join_good p148 p164

set_option maxRecDepth 30000 in
private theorem p185 : Good weight ⟨40,13,5406080,13871526⟩ := join_good p149 p165

set_option maxRecDepth 30000 in
private theorem p186 : Good weight ⟨40,14,7572270,18149133⟩ := join_good p150 p166

set_option maxRecDepth 30000 in
private theorem p187 : Good weight ⟨40,15,10103825,21881404⟩ := join_good p151 p167

set_option maxRecDepth 30000 in
private theorem p188 : Good weight ⟨40,16,13045124,25122222⟩ := join_good p152 p168

set_option maxRecDepth 30000 in
private theorem p189 : Good weight ⟨40,17,16285942,28063521⟩ := join_good p153 p169

set_option maxRecDepth 30000 in
private theorem p190 : Good weight ⟨40,18,20018213,30595076⟩ := join_good p154 p170

set_option maxRecDepth 30000 in
private theorem p191 : Good weight ⟨40,19,24295820,32761266⟩ := join_good p155 p171

set_option maxRecDepth 30000 in
private theorem p192 : Good weight ⟨40,20,5699003,11746121⟩ := join_good p156 p173

set_option maxRecDepth 30000 in
private theorem p193 : Good weight ⟨40,20,28767833,34814951⟩ := join_good p138 p172

set_option maxRecDepth 30000 in
private theorem p194 : Good weight ⟨40,21,7752688,16218134⟩ := join_good p157 p174

set_option maxRecDepth 30000 in
private theorem p195 : Good weight ⟨40,22,9918878,20495741⟩ := join_good p158 p176

set_option maxRecDepth 30000 in
private theorem p196 : Good weight ⟨40,23,12450433,24228012⟩ := join_good p159 p177

set_option maxRecDepth 30000 in
private theorem p197 : Good weight ⟨40,24,15391732,27468830⟩ := join_good p160 p178

set_option maxRecDepth 30000 in
private theorem p198 : Good weight ⟨40,25,18632550,30410129⟩ := join_good p161 p179

set_option maxRecDepth 30000 in
private theorem p199 : Good weight ⟨40,26,22364821,32941684⟩ := join_good p162 p180

set_option maxRecDepth 30000 in
private theorem p200 : Good weight ⟨40,27,26642428,35107874⟩ := join_good p163 p181

set_option maxRecDepth 30000 in
private theorem p201 : Good weight ⟨40,28,31114441,37161559⟩ := join_good p147 p182

set_option maxRecDepth 30000 in
private theorem p202 : Good weight ⟨41,12,7578174,9635449⟩ := move_good p0 41

set_option maxRecDepth 30000 in
private theorem p203 : Good weight ⟨41,13,9133595,15180713⟩ := move_good p184 41

set_option maxRecDepth 30000 in
private theorem p204 : Good weight ⟨41,14,11187280,19652726⟩ := move_good p185 41

set_option maxRecDepth 30000 in
private theorem p205 : Good weight ⟨41,15,13353470,23930333⟩ := move_good p186 41

set_option maxRecDepth 30000 in
private theorem p206 : Good weight ⟨41,16,15885025,27662604⟩ := move_good p187 41

set_option maxRecDepth 30000 in
private theorem p207 : Good weight ⟨41,17,18826324,30903422⟩ := move_good p188 41

set_option maxRecDepth 30000 in
private theorem p208 : Good weight ⟨41,18,22067142,33844721⟩ := move_good p189 41

set_option maxRecDepth 30000 in
private theorem p209 : Good weight ⟨41,19,25799413,36376276⟩ := move_good p190 41

set_option maxRecDepth 30000 in
private theorem p210 : Good weight ⟨41,20,30077020,38542466⟩ := move_good p191 41

set_option maxRecDepth 30000 in
private theorem p211 : Good weight ⟨41,20,9924782,11982057⟩ := move_good p1 41

set_option maxRecDepth 30000 in
private theorem p212 : Good weight ⟨41,21,34549033,40596151⟩ := move_good p193 41

set_option maxRecDepth 30000 in
private theorem p213 : Good weight ⟨41,21,11480203,17527321⟩ := move_good p192 41

set_option maxRecDepth 30000 in
private theorem p214 : Good weight ⟨41,22,13533888,21999334⟩ := move_good p194 41

set_option maxRecDepth 30000 in
private theorem p215 : Good weight ⟨41,22,40094297,42151572⟩ := move_good p175 41

set_option maxRecDepth 30000 in
private theorem p216 : Good weight ⟨41,23,15700078,26276941⟩ := move_good p195 41

set_option maxRecDepth 30000 in
private theorem p217 : Good weight ⟨41,24,18231633,30009212⟩ := move_good p196 41

set_option maxRecDepth 30000 in
private theorem p218 : Good weight ⟨41,25,21172932,33250030⟩ := move_good p197 41

set_option maxRecDepth 30000 in
private theorem p219 : Good weight ⟨41,26,24413750,36191329⟩ := move_good p198 41

set_option maxRecDepth 30000 in
private theorem p220 : Good weight ⟨41,27,28146021,38722884⟩ := move_good p199 41

set_option maxRecDepth 30000 in
private theorem p221 : Good weight ⟨41,28,32423628,40889074⟩ := move_good p200 41

set_option maxRecDepth 30000 in
private theorem p222 : Good weight ⟨41,29,36895641,42942759⟩ := move_good p201 41

set_option maxRecDepth 30000 in
private theorem p223 : Good weight ⟨41,30,42440905,44498180⟩ := move_good p183 41

set_option maxRecDepth 30000 in
private theorem p224 : Good weight ⟨41,12,3352395,9635449⟩ := join_good p184 p202

set_option maxRecDepth 30000 in
private theorem p225 : Good weight ⟨41,13,5406080,15180713⟩ := join_good p185 p203

set_option maxRecDepth 30000 in
private theorem p226 : Good weight ⟨41,14,7572270,19652726⟩ := join_good p186 p204

set_option maxRecDepth 30000 in
private theorem p227 : Good weight ⟨41,15,10103825,23930333⟩ := join_good p187 p205

set_option maxRecDepth 30000 in
private theorem p228 : Good weight ⟨41,16,13045124,27662604⟩ := join_good p188 p206

set_option maxRecDepth 30000 in
private theorem p229 : Good weight ⟨41,17,16285942,30903422⟩ := join_good p189 p207

set_option maxRecDepth 30000 in
private theorem p230 : Good weight ⟨41,18,20018213,33844721⟩ := join_good p190 p208

set_option maxRecDepth 30000 in
private theorem p231 : Good weight ⟨41,19,24295820,36376276⟩ := join_good p191 p209

set_option maxRecDepth 30000 in
private theorem p232 : Good weight ⟨41,20,5699003,11982057⟩ := join_good p192 p211

set_option maxRecDepth 30000 in
private theorem p233 : Good weight ⟨41,20,28767833,38542466⟩ := join_good p193 p210

set_option maxRecDepth 30000 in
private theorem p234 : Good weight ⟨41,21,7752688,17527321⟩ := join_good p194 p213

set_option maxRecDepth 30000 in
private theorem p235 : Good weight ⟨41,21,34313097,40596151⟩ := join_good p175 p212

set_option maxRecDepth 30000 in
private theorem p236 : Good weight ⟨41,22,9918878,21999334⟩ := join_good p195 p214

set_option maxRecDepth 30000 in
private theorem p237 : Good weight ⟨41,23,12450433,26276941⟩ := join_good p196 p216

set_option maxRecDepth 30000 in
private theorem p238 : Good weight ⟨41,24,15391732,30009212⟩ := join_good p197 p217

set_option maxRecDepth 30000 in
private theorem p239 : Good weight ⟨41,25,18632550,33250030⟩ := join_good p198 p218

set_option maxRecDepth 30000 in
private theorem p240 : Good weight ⟨41,26,22364821,36191329⟩ := join_good p199 p219

set_option maxRecDepth 30000 in
private theorem p241 : Good weight ⟨41,27,26642428,38722884⟩ := join_good p200 p220

set_option maxRecDepth 30000 in
private theorem p242 : Good weight ⟨41,28,31114441,40889074⟩ := join_good p201 p221

set_option maxRecDepth 30000 in
private theorem p243 : Good weight ⟨41,29,36659705,42942759⟩ := join_good p183 p222

set_option maxRecDepth 30000 in
private theorem p244 : Good weight ⟨42,12,8072551,10129826⟩ := move_good p0 42

set_option maxRecDepth 30000 in
private theorem p245 : Good weight ⟨42,13,9627972,15911026⟩ := move_good p224 42

set_option maxRecDepth 30000 in
private theorem p246 : Good weight ⟨42,14,11681657,21456290⟩ := move_good p225 42

set_option maxRecDepth 30000 in
private theorem p247 : Good weight ⟨42,15,13847847,25928303⟩ := move_good p226 42

set_option maxRecDepth 30000 in
private theorem p248 : Good weight ⟨42,16,16379402,30205910⟩ := move_good p227 42

set_option maxRecDepth 30000 in
private theorem p249 : Good weight ⟨42,17,19320701,33938181⟩ := move_good p228 42

set_option maxRecDepth 30000 in
private theorem p250 : Good weight ⟨42,18,22561519,37178999⟩ := move_good p229 42

set_option maxRecDepth 30000 in
private theorem p251 : Good weight ⟨42,19,26293790,40120298⟩ := move_good p230 42

set_option maxRecDepth 30000 in
private theorem p252 : Good weight ⟨42,20,30571397,42651853⟩ := move_good p231 42

set_option maxRecDepth 30000 in
private theorem p253 : Good weight ⟨42,20,10419159,12476434⟩ := move_good p1 42

set_option maxRecDepth 30000 in
private theorem p254 : Good weight ⟨42,21,35043410,44818043⟩ := move_good p233 42

set_option maxRecDepth 30000 in
private theorem p255 : Good weight ⟨42,21,11974580,18257634⟩ := move_good p232 42

set_option maxRecDepth 30000 in
private theorem p256 : Good weight ⟨42,22,14028265,23802898⟩ := move_good p234 42

set_option maxRecDepth 30000 in
private theorem p257 : Good weight ⟨42,22,40588674,46871728⟩ := move_good p235 42

set_option maxRecDepth 30000 in
private theorem p258 : Good weight ⟨42,23,16194455,28274911⟩ := move_good p236 42

set_option maxRecDepth 30000 in
private theorem p259 : Good weight ⟨42,23,46369874,48427149⟩ := move_good p215 42

set_option maxRecDepth 30000 in
private theorem p260 : Good weight ⟨42,24,18726010,32552518⟩ := move_good p237 42

set_option maxRecDepth 30000 in
private theorem p261 : Good weight ⟨42,25,21667309,36284789⟩ := move_good p238 42

set_option maxRecDepth 30000 in
private theorem p262 : Good weight ⟨42,26,24908127,39525607⟩ := move_good p239 42

set_option maxRecDepth 30000 in
private theorem p263 : Good weight ⟨42,27,28640398,42466906⟩ := move_good p240 42

set_option maxRecDepth 30000 in
private theorem p264 : Good weight ⟨42,28,32918005,44998461⟩ := move_good p241 42

set_option maxRecDepth 30000 in
private theorem p265 : Good weight ⟨42,29,37390018,47164651⟩ := move_good p242 42

set_option maxRecDepth 30000 in
private theorem p266 : Good weight ⟨42,30,42935282,49218336⟩ := move_good p243 42

set_option maxRecDepth 30000 in
private theorem p267 : Good weight ⟨42,31,48716482,50773757⟩ := move_good p223 42

set_option maxRecDepth 30000 in
private theorem p268 : Good weight ⟨42,12,3352395,10129826⟩ := join_good p224 p244

set_option maxRecDepth 30000 in
private theorem p269 : Good weight ⟨42,13,5406080,15911026⟩ := join_good p225 p245

set_option maxRecDepth 30000 in
private theorem p270 : Good weight ⟨42,14,7572270,21456290⟩ := join_good p226 p246

set_option maxRecDepth 30000 in
private theorem p271 : Good weight ⟨42,15,10103825,25928303⟩ := join_good p227 p247

set_option maxRecDepth 30000 in
private theorem p272 : Good weight ⟨42,16,13045124,30205910⟩ := join_good p228 p248

set_option maxRecDepth 30000 in
private theorem p273 : Good weight ⟨42,17,16285942,33938181⟩ := join_good p229 p249

set_option maxRecDepth 30000 in
private theorem p274 : Good weight ⟨42,18,20018213,37178999⟩ := join_good p230 p250

set_option maxRecDepth 30000 in
private theorem p275 : Good weight ⟨42,19,24295820,40120298⟩ := join_good p231 p251

set_option maxRecDepth 30000 in
private theorem p276 : Good weight ⟨42,20,5699003,12476434⟩ := join_good p232 p253

set_option maxRecDepth 30000 in
private theorem p277 : Good weight ⟨42,20,28767833,42651853⟩ := join_good p233 p252

set_option maxRecDepth 30000 in
private theorem p278 : Good weight ⟨42,21,7752688,18257634⟩ := join_good p234 p255

set_option maxRecDepth 30000 in
private theorem p279 : Good weight ⟨42,21,34313097,44818043⟩ := join_good p235 p254

set_option maxRecDepth 30000 in
private theorem p280 : Good weight ⟨42,22,9918878,23802898⟩ := join_good p236 p256

set_option maxRecDepth 30000 in
private theorem p281 : Good weight ⟨42,22,40094297,46871728⟩ := join_good p215 p257

set_option maxRecDepth 30000 in
private theorem p282 : Good weight ⟨42,23,12450433,28274911⟩ := join_good p237 p258

set_option maxRecDepth 30000 in
private theorem p283 : Good weight ⟨42,24,15391732,32552518⟩ := join_good p238 p260

set_option maxRecDepth 30000 in
private theorem p284 : Good weight ⟨42,25,18632550,36284789⟩ := join_good p239 p261

set_option maxRecDepth 30000 in
private theorem p285 : Good weight ⟨42,26,22364821,39525607⟩ := join_good p240 p262

set_option maxRecDepth 30000 in
private theorem p286 : Good weight ⟨42,27,26642428,42466906⟩ := join_good p241 p263

set_option maxRecDepth 30000 in
private theorem p287 : Good weight ⟨42,28,31114441,44998461⟩ := join_good p242 p264

set_option maxRecDepth 30000 in
private theorem p288 : Good weight ⟨42,29,36659705,47164651⟩ := join_good p243 p265

set_option maxRecDepth 30000 in
private theorem p289 : Good weight ⟨42,30,42440905,49218336⟩ := join_good p223 p266

set_option maxRecDepth 30000 in
private theorem p290 : Good weight ⟨43,12,8331304,10388579⟩ := move_good p0 43

set_option maxRecDepth 30000 in
private theorem p291 : Good weight ⟨43,13,9886725,16664156⟩ := move_good p268 43

set_option maxRecDepth 30000 in
private theorem p292 : Good weight ⟨43,14,11940410,22445356⟩ := move_good p269 43

set_option maxRecDepth 30000 in
private theorem p293 : Good weight ⟨43,15,14106600,27990620⟩ := move_good p270 43

set_option maxRecDepth 30000 in
private theorem p294 : Good weight ⟨43,16,16638155,32462633⟩ := move_good p271 43

set_option maxRecDepth 30000 in
private theorem p295 : Good weight ⟨43,17,19579454,36740240⟩ := move_good p272 43

set_option maxRecDepth 30000 in
private theorem p296 : Good weight ⟨43,18,22820272,40472511⟩ := move_good p273 43

set_option maxRecDepth 30000 in
private theorem p297 : Good weight ⟨43,19,26552543,43713329⟩ := move_good p274 43

set_option maxRecDepth 30000 in
private theorem p298 : Good weight ⟨43,20,30830150,46654628⟩ := move_good p275 43

set_option maxRecDepth 30000 in
private theorem p299 : Good weight ⟨43,20,10677912,12735187⟩ := move_good p1 43

set_option maxRecDepth 30000 in
private theorem p300 : Good weight ⟨43,21,35302163,49186183⟩ := move_good p277 43

set_option maxRecDepth 30000 in
private theorem p301 : Good weight ⟨43,21,12233333,19010764⟩ := move_good p276 43

set_option maxRecDepth 30000 in
private theorem p302 : Good weight ⟨43,22,40847427,51352373⟩ := move_good p279 43

set_option maxRecDepth 30000 in
private theorem p303 : Good weight ⟨43,22,14287018,24791964⟩ := move_good p278 43

set_option maxRecDepth 30000 in
private theorem p304 : Good weight ⟨43,23,16453208,30337228⟩ := move_good p280 43

set_option maxRecDepth 30000 in
private theorem p305 : Good weight ⟨43,23,46628627,53406058⟩ := move_good p281 43

set_option maxRecDepth 30000 in
private theorem p306 : Good weight ⟨43,24,18984763,34809241⟩ := move_good p282 43

set_option maxRecDepth 30000 in
private theorem p307 : Good weight ⟨43,24,52904204,54961479⟩ := move_good p259 43

set_option maxRecDepth 30000 in
private theorem p308 : Good weight ⟨43,25,21926062,39086848⟩ := move_good p283 43

set_option maxRecDepth 30000 in
private theorem p309 : Good weight ⟨43,26,25166880,42819119⟩ := move_good p284 43

set_option maxRecDepth 30000 in
private theorem p310 : Good weight ⟨43,27,28899151,46059937⟩ := move_good p285 43

set_option maxRecDepth 30000 in
private theorem p311 : Good weight ⟨43,28,33176758,49001236⟩ := move_good p286 43

set_option maxRecDepth 30000 in
private theorem p312 : Good weight ⟨43,29,37648771,51532791⟩ := move_good p287 43

set_option maxRecDepth 30000 in
private theorem p313 : Good weight ⟨43,30,43194035,53698981⟩ := move_good p288 43

set_option maxRecDepth 30000 in
private theorem p314 : Good weight ⟨43,31,48975235,55752666⟩ := move_good p289 43

set_option maxRecDepth 30000 in
private theorem p315 : Good weight ⟨43,11,1796974,30358099⟩ := FourthSuffixBank.Cert.stage43 (11,1796974,30358099) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p316 : Good weight ⟨43,32,28746962,57308087⟩ := by
  have eq : flip weight ⟨43,11,1796974,30358099⟩ = ⟨43,32,28746962,57308087⟩ := by decide +kernel
  exact eq ▸ flip_good p315

set_option maxRecDepth 30000 in
private theorem p317 : Good weight ⟨43,11,1796974,30358099⟩ := join_good p0 p315

set_option maxRecDepth 30000 in
private theorem p318 : Good weight ⟨43,12,3352395,10388579⟩ := join_good p268 p290

set_option maxRecDepth 30000 in
private theorem p319 : Good weight ⟨43,13,5406080,16664156⟩ := join_good p269 p291

set_option maxRecDepth 30000 in
private theorem p320 : Good weight ⟨43,14,7572270,22445356⟩ := join_good p270 p292

set_option maxRecDepth 30000 in
private theorem p321 : Good weight ⟨43,15,10103825,27990620⟩ := join_good p271 p293

set_option maxRecDepth 30000 in
private theorem p322 : Good weight ⟨43,16,13045124,32462633⟩ := join_good p272 p294

set_option maxRecDepth 30000 in
private theorem p323 : Good weight ⟨43,17,16285942,36740240⟩ := join_good p273 p295

set_option maxRecDepth 30000 in
private theorem p324 : Good weight ⟨43,18,20018213,40472511⟩ := join_good p274 p296

set_option maxRecDepth 30000 in
private theorem p325 : Good weight ⟨43,19,24295820,43713329⟩ := join_good p275 p297

set_option maxRecDepth 30000 in
private theorem p326 : Good weight ⟨43,20,5699003,12735187⟩ := join_good p276 p299

set_option maxRecDepth 30000 in
private theorem p327 : Good weight ⟨43,20,28767833,46654628⟩ := join_good p277 p298

set_option maxRecDepth 30000 in
private theorem p328 : Good weight ⟨43,21,7752688,19010764⟩ := join_good p278 p301

set_option maxRecDepth 30000 in
private theorem p329 : Good weight ⟨43,21,34313097,49186183⟩ := join_good p279 p300

set_option maxRecDepth 30000 in
private theorem p330 : Good weight ⟨43,22,9918878,24791964⟩ := join_good p280 p303

set_option maxRecDepth 30000 in
private theorem p331 : Good weight ⟨43,22,40094297,51352373⟩ := join_good p281 p302

set_option maxRecDepth 30000 in
private theorem p332 : Good weight ⟨43,23,12450433,30337228⟩ := join_good p282 p304

set_option maxRecDepth 30000 in
private theorem p333 : Good weight ⟨43,23,46369874,53406058⟩ := join_good p259 p305

set_option maxRecDepth 30000 in
private theorem p334 : Good weight ⟨43,24,15391732,34809241⟩ := join_good p283 p306

set_option maxRecDepth 30000 in
private theorem p335 : Good weight ⟨43,25,18632550,39086848⟩ := join_good p284 p308

set_option maxRecDepth 30000 in
private theorem p336 : Good weight ⟨43,26,22364821,42819119⟩ := join_good p285 p309

set_option maxRecDepth 30000 in
private theorem p337 : Good weight ⟨43,27,26642428,46059937⟩ := join_good p286 p310

set_option maxRecDepth 30000 in
private theorem p338 : Good weight ⟨43,28,31114441,49001236⟩ := join_good p287 p311

set_option maxRecDepth 30000 in
private theorem p339 : Good weight ⟨43,29,36659705,51532791⟩ := join_good p288 p312

set_option maxRecDepth 30000 in
private theorem p340 : Good weight ⟨43,30,42440905,53698981⟩ := join_good p289 p313

set_option maxRecDepth 30000 in
private theorem p341 : Good weight ⟨43,31,48716482,55752666⟩ := join_good p267 p314

set_option maxRecDepth 30000 in
private theorem p342 : Good weight ⟨44,12,10055805,38616930⟩ := move_good p317 44

set_option maxRecDepth 30000 in
private theorem p343 : Good weight ⟨44,13,11611226,18647410⟩ := move_good p318 44

set_option maxRecDepth 30000 in
private theorem p344 : Good weight ⟨44,14,13664911,24922987⟩ := move_good p319 44

set_option maxRecDepth 30000 in
private theorem p345 : Good weight ⟨44,15,15831101,30704187⟩ := move_good p320 44

set_option maxRecDepth 30000 in
private theorem p346 : Good weight ⟨44,16,18362656,36249451⟩ := move_good p321 44

set_option maxRecDepth 30000 in
private theorem p347 : Good weight ⟨44,17,21303955,40721464⟩ := move_good p322 44

set_option maxRecDepth 30000 in
private theorem p348 : Good weight ⟨44,18,24544773,44999071⟩ := move_good p323 44

set_option maxRecDepth 30000 in
private theorem p349 : Good weight ⟨44,19,28277044,48731342⟩ := move_good p324 44

set_option maxRecDepth 30000 in
private theorem p350 : Good weight ⟨44,20,32554651,51972160⟩ := move_good p325 44

set_option maxRecDepth 30000 in
private theorem p351 : Good weight ⟨44,20,12402413,14459688⟩ := move_good p1 44

set_option maxRecDepth 30000 in
private theorem p352 : Good weight ⟨44,21,37026664,54913459⟩ := move_good p327 44

set_option maxRecDepth 30000 in
private theorem p353 : Good weight ⟨44,21,13957834,20994018⟩ := move_good p326 44

set_option maxRecDepth 30000 in
private theorem p354 : Good weight ⟨44,22,42571928,57445014⟩ := move_good p329 44

set_option maxRecDepth 30000 in
private theorem p355 : Good weight ⟨44,22,16011519,27269595⟩ := move_good p328 44

set_option maxRecDepth 30000 in
private theorem p356 : Good weight ⟨44,23,18177709,33050795⟩ := move_good p330 44

set_option maxRecDepth 30000 in
private theorem p357 : Good weight ⟨44,23,48353128,59611204⟩ := move_good p331 44

set_option maxRecDepth 30000 in
private theorem p358 : Good weight ⟨44,24,20709264,38596059⟩ := move_good p332 44

set_option maxRecDepth 30000 in
private theorem p359 : Good weight ⟨44,24,54628705,61664889⟩ := move_good p333 44

set_option maxRecDepth 30000 in
private theorem p360 : Good weight ⟨44,25,23650563,43068072⟩ := move_good p334 44

set_option maxRecDepth 30000 in
private theorem p361 : Good weight ⟨44,25,61163035,63220310⟩ := move_good p307 44

set_option maxRecDepth 30000 in
private theorem p362 : Good weight ⟨44,26,26891381,47345679⟩ := move_good p335 44

set_option maxRecDepth 30000 in
private theorem p363 : Good weight ⟨44,27,30623652,51077950⟩ := move_good p336 44

set_option maxRecDepth 30000 in
private theorem p364 : Good weight ⟨44,28,34901259,54318768⟩ := move_good p337 44

set_option maxRecDepth 30000 in
private theorem p365 : Good weight ⟨44,29,39373272,57260067⟩ := move_good p338 44

set_option maxRecDepth 30000 in
private theorem p366 : Good weight ⟨44,30,44918536,59791622⟩ := move_good p339 44

set_option maxRecDepth 30000 in
private theorem p367 : Good weight ⟨44,31,50699736,61957812⟩ := move_good p340 44

set_option maxRecDepth 30000 in
private theorem p368 : Good weight ⟨44,32,56975313,64011497⟩ := move_good p341 44

set_option maxRecDepth 30000 in
private theorem p369 : Good weight ⟨44,11,1796974,34583004⟩ := FourthSuffixBank.Cert.stage44 (11,1796974,34583004) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p370 : Good weight ⟨44,33,32780888,65566918⟩ := by
  have eq : flip weight ⟨44,11,1796974,34583004⟩ = ⟨44,33,32780888,65566918⟩ := by decide +kernel
  exact eq ▸ flip_good p369

set_option maxRecDepth 30000 in
private theorem p371 : Good weight ⟨44,11,1796974,34583004⟩ := join_good p317 p369

set_option maxRecDepth 30000 in
private theorem p372 : Good weight ⟨44,12,3352395,38616930⟩ := join_good p318 p342

set_option maxRecDepth 30000 in
private theorem p373 : Good weight ⟨44,13,5406080,18647410⟩ := join_good p319 p343

set_option maxRecDepth 30000 in
private theorem p374 : Good weight ⟨44,14,7572270,24922987⟩ := join_good p320 p344

set_option maxRecDepth 30000 in
private theorem p375 : Good weight ⟨44,15,10103825,30704187⟩ := join_good p321 p345

set_option maxRecDepth 30000 in
private theorem p376 : Good weight ⟨44,16,13045124,36249451⟩ := join_good p322 p346

set_option maxRecDepth 30000 in
private theorem p377 : Good weight ⟨44,17,16285942,40721464⟩ := join_good p323 p347

set_option maxRecDepth 30000 in
private theorem p378 : Good weight ⟨44,18,20018213,44999071⟩ := join_good p324 p348

set_option maxRecDepth 30000 in
private theorem p379 : Good weight ⟨44,19,24295820,48731342⟩ := join_good p325 p349

set_option maxRecDepth 30000 in
private theorem p380 : Good weight ⟨44,20,5699003,14459688⟩ := join_good p326 p351

set_option maxRecDepth 30000 in
private theorem p381 : Good weight ⟨44,20,28767833,51972160⟩ := join_good p327 p350

set_option maxRecDepth 30000 in
private theorem p382 : Good weight ⟨44,21,7752688,20994018⟩ := join_good p328 p353

set_option maxRecDepth 30000 in
private theorem p383 : Good weight ⟨44,21,34313097,54913459⟩ := join_good p329 p352

set_option maxRecDepth 30000 in
private theorem p384 : Good weight ⟨44,22,9918878,27269595⟩ := join_good p330 p355

set_option maxRecDepth 30000 in
private theorem p385 : Good weight ⟨44,22,40094297,57445014⟩ := join_good p331 p354

set_option maxRecDepth 30000 in
private theorem p386 : Good weight ⟨44,23,12450433,33050795⟩ := join_good p332 p356

set_option maxRecDepth 30000 in
private theorem p387 : Good weight ⟨44,23,46369874,59611204⟩ := join_good p333 p357

set_option maxRecDepth 30000 in
private theorem p388 : Good weight ⟨44,24,15391732,38596059⟩ := join_good p334 p358

set_option maxRecDepth 30000 in
private theorem p389 : Good weight ⟨44,24,52904204,61664889⟩ := join_good p307 p359

set_option maxRecDepth 30000 in
private theorem p390 : Good weight ⟨44,25,18632550,43068072⟩ := join_good p335 p360

set_option maxRecDepth 30000 in
private theorem p391 : Good weight ⟨44,26,22364821,47345679⟩ := join_good p336 p362

set_option maxRecDepth 30000 in
private theorem p392 : Good weight ⟨44,27,26642428,51077950⟩ := join_good p337 p363

set_option maxRecDepth 30000 in
private theorem p393 : Good weight ⟨44,28,31114441,54318768⟩ := join_good p338 p364

set_option maxRecDepth 30000 in
private theorem p394 : Good weight ⟨44,29,36659705,57260067⟩ := join_good p339 p365

set_option maxRecDepth 30000 in
private theorem p395 : Good weight ⟨44,30,42440905,59791622⟩ := join_good p340 p366

set_option maxRecDepth 30000 in
private theorem p396 : Good weight ⟨44,31,48716482,61957812⟩ := join_good p341 p367

set_option maxRecDepth 30000 in
private theorem p397 : Good weight ⟨44,32,28746962,64011497⟩ := join_good p316 p368

set_option maxRecDepth 30000 in
private theorem p398 : Good weight ⟨45,12,12101030,44887060⟩ := move_good p371 45

set_option maxRecDepth 30000 in
private theorem p399 : Good weight ⟨45,13,13656451,48920986⟩ := move_good p372 45

set_option maxRecDepth 30000 in
private theorem p400 : Good weight ⟨45,14,15710136,28951466⟩ := move_good p373 45

set_option maxRecDepth 30000 in
private theorem p401 : Good weight ⟨45,15,17876326,35227043⟩ := move_good p374 45

set_option maxRecDepth 30000 in
private theorem p402 : Good weight ⟨45,16,20407881,41008243⟩ := move_good p375 45

set_option maxRecDepth 30000 in
private theorem p403 : Good weight ⟨45,17,23349180,46553507⟩ := move_good p376 45

set_option maxRecDepth 30000 in
private theorem p404 : Good weight ⟨45,18,26589998,51025520⟩ := move_good p377 45

set_option maxRecDepth 30000 in
private theorem p405 : Good weight ⟨45,19,30322269,55303127⟩ := move_good p378 45

set_option maxRecDepth 30000 in
private theorem p406 : Good weight ⟨45,20,34599876,59035398⟩ := move_good p379 45

set_option maxRecDepth 30000 in
private theorem p407 : Good weight ⟨45,20,14447638,16504913⟩ := move_good p1 45

set_option maxRecDepth 30000 in
private theorem p408 : Good weight ⟨45,21,39071889,62276216⟩ := move_good p381 45

set_option maxRecDepth 30000 in
private theorem p409 : Good weight ⟨45,21,16003059,24763744⟩ := move_good p380 45

set_option maxRecDepth 30000 in
private theorem p410 : Good weight ⟨45,22,44617153,65217515⟩ := move_good p383 45

set_option maxRecDepth 30000 in
private theorem p411 : Good weight ⟨45,22,18056744,31298074⟩ := move_good p382 45

set_option maxRecDepth 30000 in
private theorem p412 : Good weight ⟨45,23,50398353,67749070⟩ := move_good p385 45

set_option maxRecDepth 30000 in
private theorem p413 : Good weight ⟨45,23,20222934,37573651⟩ := move_good p384 45

set_option maxRecDepth 30000 in
private theorem p414 : Good weight ⟨45,24,22754489,43354851⟩ := move_good p386 45

set_option maxRecDepth 30000 in
private theorem p415 : Good weight ⟨45,24,56673930,69915260⟩ := move_good p387 45

set_option maxRecDepth 30000 in
private theorem p416 : Good weight ⟨45,25,25695788,48900115⟩ := move_good p388 45

set_option maxRecDepth 30000 in
private theorem p417 : Good weight ⟨45,25,63208260,71968945⟩ := move_good p389 45

set_option maxRecDepth 30000 in
private theorem p418 : Good weight ⟨45,26,28936606,53372128⟩ := move_good p390 45

set_option maxRecDepth 30000 in
private theorem p419 : Good weight ⟨45,26,71467091,73524366⟩ := move_good p361 45

set_option maxRecDepth 30000 in
private theorem p420 : Good weight ⟨45,27,32668877,57649735⟩ := move_good p391 45

set_option maxRecDepth 30000 in
private theorem p421 : Good weight ⟨45,28,36946484,61382006⟩ := move_good p392 45

set_option maxRecDepth 30000 in
private theorem p422 : Good weight ⟨45,29,41418497,64622824⟩ := move_good p393 45

set_option maxRecDepth 30000 in
private theorem p423 : Good weight ⟨45,30,46963761,67564123⟩ := move_good p394 45

set_option maxRecDepth 30000 in
private theorem p424 : Good weight ⟨45,31,52744961,70095678⟩ := move_good p395 45

set_option maxRecDepth 30000 in
private theorem p425 : Good weight ⟨45,32,59020538,72261868⟩ := move_good p396 45

set_option maxRecDepth 30000 in
private theorem p426 : Good weight ⟨45,33,39051018,74315553⟩ := move_good p397 45

set_option maxRecDepth 30000 in
private theorem p427 : Good weight ⟨45,11,1796974,39810330⟩ := FourthSuffixBank.Cert.stage45 (11,1796974,39810330) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p428 : Good weight ⟨45,34,37857618,75870974⟩ := by
  have eq : flip weight ⟨45,11,1796974,39810330⟩ = ⟨45,34,37857618,75870974⟩ := by decide +kernel
  exact eq ▸ flip_good p427

set_option maxRecDepth 30000 in
private theorem p429 : Good weight ⟨45,11,1796974,39810330⟩ := join_good p371 p427

set_option maxRecDepth 30000 in
private theorem p430 : Good weight ⟨45,12,3352395,44887060⟩ := join_good p372 p398

set_option maxRecDepth 30000 in
private theorem p431 : Good weight ⟨45,13,5406080,48920986⟩ := join_good p373 p399

set_option maxRecDepth 30000 in
private theorem p432 : Good weight ⟨45,14,7572270,28951466⟩ := join_good p374 p400

set_option maxRecDepth 30000 in
private theorem p433 : Good weight ⟨45,15,10103825,35227043⟩ := join_good p375 p401

set_option maxRecDepth 30000 in
private theorem p434 : Good weight ⟨45,16,13045124,41008243⟩ := join_good p376 p402

set_option maxRecDepth 30000 in
private theorem p435 : Good weight ⟨45,17,16285942,46553507⟩ := join_good p377 p403

set_option maxRecDepth 30000 in
private theorem p436 : Good weight ⟨45,18,20018213,51025520⟩ := join_good p378 p404

set_option maxRecDepth 30000 in
private theorem p437 : Good weight ⟨45,19,24295820,55303127⟩ := join_good p379 p405

set_option maxRecDepth 30000 in
private theorem p438 : Good weight ⟨45,20,5699003,16504913⟩ := join_good p380 p407

set_option maxRecDepth 30000 in
private theorem p439 : Good weight ⟨45,20,28767833,59035398⟩ := join_good p381 p406

set_option maxRecDepth 30000 in
private theorem p440 : Good weight ⟨45,21,7752688,24763744⟩ := join_good p382 p409

set_option maxRecDepth 30000 in
private theorem p441 : Good weight ⟨45,21,34313097,62276216⟩ := join_good p383 p408

set_option maxRecDepth 30000 in
private theorem p442 : Good weight ⟨45,22,9918878,31298074⟩ := join_good p384 p411

set_option maxRecDepth 30000 in
private theorem p443 : Good weight ⟨45,22,40094297,65217515⟩ := join_good p385 p410

set_option maxRecDepth 30000 in
private theorem p444 : Good weight ⟨45,23,12450433,37573651⟩ := join_good p386 p413

set_option maxRecDepth 30000 in
private theorem p445 : Good weight ⟨45,23,46369874,67749070⟩ := join_good p387 p412

set_option maxRecDepth 30000 in
private theorem p446 : Good weight ⟨45,24,15391732,43354851⟩ := join_good p388 p414

set_option maxRecDepth 30000 in
private theorem p447 : Good weight ⟨45,24,52904204,69915260⟩ := join_good p389 p415

set_option maxRecDepth 30000 in
private theorem p448 : Good weight ⟨45,25,18632550,48900115⟩ := join_good p390 p416

set_option maxRecDepth 30000 in
private theorem p449 : Good weight ⟨45,25,61163035,71968945⟩ := join_good p361 p417

set_option maxRecDepth 30000 in
private theorem p450 : Good weight ⟨45,26,22364821,53372128⟩ := join_good p391 p418

set_option maxRecDepth 30000 in
private theorem p451 : Good weight ⟨45,27,26642428,57649735⟩ := join_good p392 p420

set_option maxRecDepth 30000 in
private theorem p452 : Good weight ⟨45,28,31114441,61382006⟩ := join_good p393 p421

set_option maxRecDepth 30000 in
private theorem p453 : Good weight ⟨45,29,36659705,64622824⟩ := join_good p394 p422

set_option maxRecDepth 30000 in
private theorem p454 : Good weight ⟨45,30,42440905,67564123⟩ := join_good p395 p423

set_option maxRecDepth 30000 in
private theorem p455 : Good weight ⟨45,31,48716482,70095678⟩ := join_good p396 p424

set_option maxRecDepth 30000 in
private theorem p456 : Good weight ⟨45,32,28746962,72261868⟩ := join_good p397 p425

set_option maxRecDepth 30000 in
private theorem p457 : Good weight ⟨45,33,32780888,74315553⟩ := join_good p370 p426

set_option maxRecDepth 30000 in
private theorem p458 : Good weight ⟨46,12,12860465,50873821⟩ := move_good p429 46

set_option maxRecDepth 30000 in
private theorem p459 : Good weight ⟨46,13,14415886,55950551⟩ := move_good p430 46

set_option maxRecDepth 30000 in
private theorem p460 : Good weight ⟨46,14,16469571,59984477⟩ := move_good p431 46

set_option maxRecDepth 30000 in
private theorem p461 : Good weight ⟨46,15,18635761,40014957⟩ := move_good p432 46

set_option maxRecDepth 30000 in
private theorem p462 : Good weight ⟨46,16,21167316,46290534⟩ := move_good p433 46

set_option maxRecDepth 30000 in
private theorem p463 : Good weight ⟨46,17,24108615,52071734⟩ := move_good p434 46

set_option maxRecDepth 30000 in
private theorem p464 : Good weight ⟨46,18,27349433,57616998⟩ := move_good p435 46

set_option maxRecDepth 30000 in
private theorem p465 : Good weight ⟨46,19,31081704,62089011⟩ := move_good p436 46

set_option maxRecDepth 30000 in
private theorem p466 : Good weight ⟨46,20,35359311,66366618⟩ := move_good p437 46

set_option maxRecDepth 30000 in
private theorem p467 : Good weight ⟨46,20,15207073,17264348⟩ := move_good p1 46

set_option maxRecDepth 30000 in
private theorem p468 : Good weight ⟨46,21,39831324,70098889⟩ := move_good p439 46

set_option maxRecDepth 30000 in
private theorem p469 : Good weight ⟨46,21,16762494,27568404⟩ := move_good p438 46

set_option maxRecDepth 30000 in
private theorem p470 : Good weight ⟨46,22,45376588,73339707⟩ := move_good p441 46

set_option maxRecDepth 30000 in
private theorem p471 : Good weight ⟨46,22,18816179,35827235⟩ := move_good p440 46

set_option maxRecDepth 30000 in
private theorem p472 : Good weight ⟨46,23,51157788,76281006⟩ := move_good p443 46

set_option maxRecDepth 30000 in
private theorem p473 : Good weight ⟨46,23,20982369,42361565⟩ := move_good p442 46

set_option maxRecDepth 30000 in
private theorem p474 : Good weight ⟨46,24,23513924,48637142⟩ := move_good p444 46

set_option maxRecDepth 30000 in
private theorem p475 : Good weight ⟨46,24,57433365,78812561⟩ := move_good p445 46

set_option maxRecDepth 30000 in
private theorem p476 : Good weight ⟨46,25,26455223,54418342⟩ := move_good p446 46

set_option maxRecDepth 30000 in
private theorem p477 : Good weight ⟨46,25,63967695,80978751⟩ := move_good p447 46

set_option maxRecDepth 30000 in
private theorem p478 : Good weight ⟨46,26,29696041,59963606⟩ := move_good p448 46

set_option maxRecDepth 30000 in
private theorem p479 : Good weight ⟨46,26,72226526,83032436⟩ := move_good p449 46

set_option maxRecDepth 30000 in
private theorem p480 : Good weight ⟨46,27,33428312,64435619⟩ := move_good p450 46

set_option maxRecDepth 30000 in
private theorem p481 : Good weight ⟨46,27,82530582,84587857⟩ := move_good p419 46

set_option maxRecDepth 30000 in
private theorem p482 : Good weight ⟨46,28,37705919,68713226⟩ := move_good p451 46

set_option maxRecDepth 30000 in
private theorem p483 : Good weight ⟨46,29,42177932,72445497⟩ := move_good p452 46

set_option maxRecDepth 30000 in
private theorem p484 : Good weight ⟨46,30,47723196,75686315⟩ := move_good p453 46

set_option maxRecDepth 30000 in
private theorem p485 : Good weight ⟨46,31,53504396,78627614⟩ := move_good p454 46

set_option maxRecDepth 30000 in
private theorem p486 : Good weight ⟨46,32,59779973,81159169⟩ := move_good p455 46

set_option maxRecDepth 30000 in
private theorem p487 : Good weight ⟨46,33,39810453,83325359⟩ := move_good p456 46

set_option maxRecDepth 30000 in
private theorem p488 : Good weight ⟨46,34,43844379,85379044⟩ := move_good p457 46

set_option maxRecDepth 30000 in
private theorem p489 : Good weight ⟨46,11,1796974,44440981⟩ := FourthSuffixBank.Cert.stage46 (11,1796974,44440981) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p490 : Good weight ⟨46,35,44290458,86934465⟩ := by
  have eq : flip weight ⟨46,11,1796974,44440981⟩ = ⟨46,35,44290458,86934465⟩ := by decide +kernel
  exact eq ▸ flip_good p489

set_option maxRecDepth 30000 in
private theorem p491 : Good weight ⟨46,11,1796974,44440981⟩ := join_good p429 p489

set_option maxRecDepth 30000 in
private theorem p492 : Good weight ⟨46,12,3352395,50873821⟩ := join_good p430 p458

set_option maxRecDepth 30000 in
private theorem p493 : Good weight ⟨46,13,5406080,55950551⟩ := join_good p431 p459

set_option maxRecDepth 30000 in
private theorem p494 : Good weight ⟨46,14,7572270,59984477⟩ := join_good p432 p460

set_option maxRecDepth 30000 in
private theorem p495 : Good weight ⟨46,15,10103825,40014957⟩ := join_good p433 p461

set_option maxRecDepth 30000 in
private theorem p496 : Good weight ⟨46,16,13045124,46290534⟩ := join_good p434 p462

set_option maxRecDepth 30000 in
private theorem p497 : Good weight ⟨46,17,16285942,52071734⟩ := join_good p435 p463

set_option maxRecDepth 30000 in
private theorem p498 : Good weight ⟨46,18,20018213,57616998⟩ := join_good p436 p464

set_option maxRecDepth 30000 in
private theorem p499 : Good weight ⟨46,19,24295820,62089011⟩ := join_good p437 p465

set_option maxRecDepth 30000 in
private theorem p500 : Good weight ⟨46,20,5699003,17264348⟩ := join_good p438 p467

set_option maxRecDepth 30000 in
private theorem p501 : Good weight ⟨46,20,28767833,66366618⟩ := join_good p439 p466

set_option maxRecDepth 30000 in
private theorem p502 : Good weight ⟨46,21,7752688,27568404⟩ := join_good p440 p469

set_option maxRecDepth 30000 in
private theorem p503 : Good weight ⟨46,21,34313097,70098889⟩ := join_good p441 p468

set_option maxRecDepth 30000 in
private theorem p504 : Good weight ⟨46,22,9918878,35827235⟩ := join_good p442 p471

set_option maxRecDepth 30000 in
private theorem p505 : Good weight ⟨46,22,40094297,73339707⟩ := join_good p443 p470

set_option maxRecDepth 30000 in
private theorem p506 : Good weight ⟨46,23,12450433,42361565⟩ := join_good p444 p473

set_option maxRecDepth 30000 in
private theorem p507 : Good weight ⟨46,23,46369874,76281006⟩ := join_good p445 p472

set_option maxRecDepth 30000 in
private theorem p508 : Good weight ⟨46,24,15391732,48637142⟩ := join_good p446 p474

set_option maxRecDepth 30000 in
private theorem p509 : Good weight ⟨46,24,52904204,78812561⟩ := join_good p447 p475

set_option maxRecDepth 30000 in
private theorem p510 : Good weight ⟨46,25,18632550,54418342⟩ := join_good p448 p476

set_option maxRecDepth 30000 in
private theorem p511 : Good weight ⟨46,25,61163035,80978751⟩ := join_good p449 p477

set_option maxRecDepth 30000 in
private theorem p512 : Good weight ⟨46,26,22364821,59963606⟩ := join_good p450 p478

set_option maxRecDepth 30000 in
private theorem p513 : Good weight ⟨46,26,71467091,83032436⟩ := join_good p419 p479

set_option maxRecDepth 30000 in
private theorem p514 : Good weight ⟨46,27,26642428,64435619⟩ := join_good p451 p480

set_option maxRecDepth 30000 in
private theorem p515 : Good weight ⟨46,28,31114441,68713226⟩ := join_good p452 p482

set_option maxRecDepth 30000 in
private theorem p516 : Good weight ⟨46,29,36659705,72445497⟩ := join_good p453 p483

set_option maxRecDepth 30000 in
private theorem p517 : Good weight ⟨46,30,42440905,75686315⟩ := join_good p454 p484

set_option maxRecDepth 30000 in
private theorem p518 : Good weight ⟨46,31,48716482,78627614⟩ := join_good p455 p485

set_option maxRecDepth 30000 in
private theorem p519 : Good weight ⟨46,32,28746962,81159169⟩ := join_good p456 p486

set_option maxRecDepth 30000 in
private theorem p520 : Good weight ⟨46,33,32780888,83325359⟩ := join_good p457 p487

set_option maxRecDepth 30000 in
private theorem p521 : Good weight ⟨46,34,37857618,85379044⟩ := join_good p428 p488

set_option maxRecDepth 30000 in
private theorem p522 : Good weight ⟨47,12,13255551,55899558⟩ := move_good p491 47

set_option maxRecDepth 30000 in
private theorem p523 : Good weight ⟨47,13,14810972,62332398⟩ := move_good p492 47

set_option maxRecDepth 30000 in
private theorem p524 : Good weight ⟨47,14,16864657,67409128⟩ := move_good p493 47

set_option maxRecDepth 30000 in
private theorem p525 : Good weight ⟨47,15,19030847,71443054⟩ := move_good p494 47

set_option maxRecDepth 30000 in
private theorem p526 : Good weight ⟨47,16,21562402,51473534⟩ := move_good p495 47

set_option maxRecDepth 30000 in
private theorem p527 : Good weight ⟨47,17,24503701,57749111⟩ := move_good p496 47

set_option maxRecDepth 30000 in
private theorem p528 : Good weight ⟨47,18,27744519,63530311⟩ := move_good p497 47

set_option maxRecDepth 30000 in
private theorem p529 : Good weight ⟨47,19,31476790,69075575⟩ := move_good p498 47

set_option maxRecDepth 30000 in
private theorem p530 : Good weight ⟨47,20,35754397,73547588⟩ := move_good p499 47

set_option maxRecDepth 30000 in
private theorem p531 : Good weight ⟨47,20,15602159,17659434⟩ := move_good p1 47

set_option maxRecDepth 30000 in
private theorem p532 : Good weight ⟨47,21,40226410,77825195⟩ := move_good p501 47

set_option maxRecDepth 30000 in
private theorem p533 : Good weight ⟨47,21,17157580,28722925⟩ := move_good p500 47

set_option maxRecDepth 30000 in
private theorem p534 : Good weight ⟨47,22,45771674,81557466⟩ := move_good p503 47

set_option maxRecDepth 30000 in
private theorem p535 : Good weight ⟨47,22,19211265,39026981⟩ := move_good p502 47

set_option maxRecDepth 30000 in
private theorem p536 : Good weight ⟨47,23,51552874,84798284⟩ := move_good p505 47

set_option maxRecDepth 30000 in
private theorem p537 : Good weight ⟨47,23,21377455,47285812⟩ := move_good p504 47

set_option maxRecDepth 30000 in
private theorem p538 : Good weight ⟨47,24,57828451,87739583⟩ := move_good p507 47

set_option maxRecDepth 30000 in
private theorem p539 : Good weight ⟨47,24,23909010,53820142⟩ := move_good p506 47

set_option maxRecDepth 30000 in
private theorem p540 : Good weight ⟨47,25,26850309,60095719⟩ := move_good p508 47

set_option maxRecDepth 30000 in
private theorem p541 : Good weight ⟨47,25,64362781,90271138⟩ := move_good p509 47

set_option maxRecDepth 30000 in
private theorem p542 : Good weight ⟨47,26,30091127,65876919⟩ := move_good p510 47

set_option maxRecDepth 30000 in
private theorem p543 : Good weight ⟨47,26,72621612,92437328⟩ := move_good p511 47

set_option maxRecDepth 30000 in
private theorem p544 : Good weight ⟨47,27,33823398,71422183⟩ := move_good p512 47

set_option maxRecDepth 30000 in
private theorem p545 : Good weight ⟨47,27,82925668,94491013⟩ := move_good p513 47

set_option maxRecDepth 30000 in
private theorem p546 : Good weight ⟨47,28,38101005,75894196⟩ := move_good p514 47

set_option maxRecDepth 30000 in
private theorem p547 : Good weight ⟨47,28,93989159,96046434⟩ := move_good p481 47

set_option maxRecDepth 30000 in
private theorem p548 : Good weight ⟨47,29,42573018,80171803⟩ := move_good p515 47

set_option maxRecDepth 30000 in
private theorem p549 : Good weight ⟨47,30,48118282,83904074⟩ := move_good p516 47

set_option maxRecDepth 30000 in
private theorem p550 : Good weight ⟨47,31,53899482,87144892⟩ := move_good p517 47

set_option maxRecDepth 30000 in
private theorem p551 : Good weight ⟨47,32,60175059,90086191⟩ := move_good p518 47

set_option maxRecDepth 30000 in
private theorem p552 : Good weight ⟨47,33,40205539,92617746⟩ := move_good p519 47

set_option maxRecDepth 30000 in
private theorem p553 : Good weight ⟨47,34,44239465,94783936⟩ := move_good p520 47

set_option maxRecDepth 30000 in
private theorem p554 : Good weight ⟨47,35,49316195,96837621⟩ := move_good p521 47

set_option maxRecDepth 30000 in
private theorem p555 : Good weight ⟨47,11,1796974,50498699⟩ := FourthSuffixBank.Cert.stage47 (11,1796974,50498699) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p556 : Good weight ⟨47,36,49691317,98393042⟩ := by
  have eq : flip weight ⟨47,11,1796974,50498699⟩ = ⟨47,36,49691317,98393042⟩ := by decide +kernel
  exact eq ▸ flip_good p555

set_option maxRecDepth 30000 in
private theorem p557 : Good weight ⟨47,11,1796974,50498699⟩ := join_good p491 p555

set_option maxRecDepth 30000 in
private theorem p558 : Good weight ⟨47,12,3352395,55899558⟩ := join_good p492 p522

set_option maxRecDepth 30000 in
private theorem p559 : Good weight ⟨47,13,5406080,62332398⟩ := join_good p493 p523

set_option maxRecDepth 30000 in
private theorem p560 : Good weight ⟨47,14,7572270,67409128⟩ := join_good p494 p524

set_option maxRecDepth 30000 in
private theorem p561 : Good weight ⟨47,15,10103825,71443054⟩ := join_good p495 p525

set_option maxRecDepth 30000 in
private theorem p562 : Good weight ⟨47,16,13045124,51473534⟩ := join_good p496 p526

set_option maxRecDepth 30000 in
private theorem p563 : Good weight ⟨47,17,16285942,57749111⟩ := join_good p497 p527

set_option maxRecDepth 30000 in
private theorem p564 : Good weight ⟨47,18,20018213,63530311⟩ := join_good p498 p528

set_option maxRecDepth 30000 in
private theorem p565 : Good weight ⟨47,19,24295820,69075575⟩ := join_good p499 p529

set_option maxRecDepth 30000 in
private theorem p566 : Good weight ⟨47,20,5699003,17659434⟩ := join_good p500 p531

set_option maxRecDepth 30000 in
private theorem p567 : Good weight ⟨47,20,28767833,73547588⟩ := join_good p501 p530

set_option maxRecDepth 30000 in
private theorem p568 : Good weight ⟨47,21,7752688,28722925⟩ := join_good p502 p533

set_option maxRecDepth 30000 in
private theorem p569 : Good weight ⟨47,21,34313097,77825195⟩ := join_good p503 p532

set_option maxRecDepth 30000 in
private theorem p570 : Good weight ⟨47,22,9918878,39026981⟩ := join_good p504 p535

set_option maxRecDepth 30000 in
private theorem p571 : Good weight ⟨47,22,40094297,81557466⟩ := join_good p505 p534

set_option maxRecDepth 30000 in
private theorem p572 : Good weight ⟨47,23,12450433,47285812⟩ := join_good p506 p537

set_option maxRecDepth 30000 in
private theorem p573 : Good weight ⟨47,23,12450433,76281006⟩ := join_good p572 p507

set_option maxRecDepth 30000 in
private theorem p574 : Good weight ⟨47,23,12450433,84798284⟩ := join_good p573 p536

set_option maxRecDepth 30000 in
private theorem p575 : Good weight ⟨47,24,15391732,53820142⟩ := join_good p508 p539

set_option maxRecDepth 30000 in
private theorem p576 : Good weight ⟨47,24,15391732,78812561⟩ := join_good p575 p509

set_option maxRecDepth 30000 in
private theorem p577 : Good weight ⟨47,24,15391732,87739583⟩ := join_good p576 p538

set_option maxRecDepth 30000 in
private theorem p578 : Good weight ⟨47,25,18632550,60095719⟩ := join_good p510 p540

set_option maxRecDepth 30000 in
private theorem p579 : Good weight ⟨47,25,61163035,90271138⟩ := join_good p511 p541

set_option maxRecDepth 30000 in
private theorem p580 : Good weight ⟨47,26,22364821,65876919⟩ := join_good p512 p542

set_option maxRecDepth 30000 in
private theorem p581 : Good weight ⟨47,26,71467091,92437328⟩ := join_good p513 p543

set_option maxRecDepth 30000 in
private theorem p582 : Good weight ⟨47,27,26642428,71422183⟩ := join_good p514 p544

set_option maxRecDepth 30000 in
private theorem p583 : Good weight ⟨47,27,82530582,94491013⟩ := join_good p481 p545

set_option maxRecDepth 30000 in
private theorem p584 : Good weight ⟨47,28,31114441,75894196⟩ := join_good p515 p546

set_option maxRecDepth 30000 in
private theorem p585 : Good weight ⟨47,29,36659705,80171803⟩ := join_good p516 p548

set_option maxRecDepth 30000 in
private theorem p586 : Good weight ⟨47,30,42440905,83904074⟩ := join_good p517 p549

set_option maxRecDepth 30000 in
private theorem p587 : Good weight ⟨47,31,48716482,87144892⟩ := join_good p518 p550

set_option maxRecDepth 30000 in
private theorem p588 : Good weight ⟨47,32,28746962,90086191⟩ := join_good p519 p551

set_option maxRecDepth 30000 in
private theorem p589 : Good weight ⟨47,33,32780888,92617746⟩ := join_good p520 p552

set_option maxRecDepth 30000 in
private theorem p590 : Good weight ⟨47,34,37857618,94783936⟩ := join_good p521 p553

set_option maxRecDepth 30000 in
private theorem p591 : Good weight ⟨47,35,44290458,96837621⟩ := join_good p490 p554

set_option maxRecDepth 30000 in
private theorem p592 : Good weight ⟨48,12,14077372,62779097⟩ := move_good p557 48

set_option maxRecDepth 30000 in
private theorem p593 : Good weight ⟨48,13,15632793,68179956⟩ := move_good p558 48

set_option maxRecDepth 30000 in
private theorem p594 : Good weight ⟨48,14,17686478,74612796⟩ := move_good p559 48

set_option maxRecDepth 30000 in
private theorem p595 : Good weight ⟨48,15,19852668,79689526⟩ := move_good p560 48

set_option maxRecDepth 30000 in
private theorem p596 : Good weight ⟨48,16,22384223,83723452⟩ := move_good p561 48

set_option maxRecDepth 30000 in
private theorem p597 : Good weight ⟨48,17,25325522,63753932⟩ := move_good p562 48

set_option maxRecDepth 30000 in
private theorem p598 : Good weight ⟨48,18,28566340,70029509⟩ := move_good p563 48

set_option maxRecDepth 30000 in
private theorem p599 : Good weight ⟨48,19,32298611,75810709⟩ := move_good p564 48

set_option maxRecDepth 30000 in
private theorem p600 : Good weight ⟨48,20,36576218,81355973⟩ := move_good p565 48

set_option maxRecDepth 30000 in
private theorem p601 : Good weight ⟨48,20,16423980,18481255⟩ := move_good p1 48

set_option maxRecDepth 30000 in
private theorem p602 : Good weight ⟨48,21,41048231,85827986⟩ := move_good p567 48

set_option maxRecDepth 30000 in
private theorem p603 : Good weight ⟨48,21,17979401,29939832⟩ := move_good p566 48

set_option maxRecDepth 30000 in
private theorem p604 : Good weight ⟨48,22,46593495,90105593⟩ := move_good p569 48

set_option maxRecDepth 30000 in
private theorem p605 : Good weight ⟨48,22,20033086,41003323⟩ := move_good p568 48

set_option maxRecDepth 30000 in
private theorem p606 : Good weight ⟨48,23,52374695,93837864⟩ := move_good p571 48

set_option maxRecDepth 30000 in
private theorem p607 : Good weight ⟨48,24,24730831,97078682⟩ := move_good p574 48

set_option maxRecDepth 30000 in
private theorem p608 : Good weight ⟨48,25,27672130,100019981⟩ := move_good p577 48

set_option maxRecDepth 30000 in
private theorem p609 : Good weight ⟨48,26,30912948,72376117⟩ := move_good p578 48

set_option maxRecDepth 30000 in
private theorem p610 : Good weight ⟨48,26,73443433,102551536⟩ := move_good p579 48

set_option maxRecDepth 30000 in
private theorem p611 : Good weight ⟨48,27,34645219,78157317⟩ := move_good p580 48

set_option maxRecDepth 30000 in
private theorem p612 : Good weight ⟨48,27,83747489,104717726⟩ := move_good p581 48

set_option maxRecDepth 30000 in
private theorem p613 : Good weight ⟨48,28,38922826,83702581⟩ := move_good p582 48

set_option maxRecDepth 30000 in
private theorem p614 : Good weight ⟨48,28,94810980,106771411⟩ := move_good p583 48

set_option maxRecDepth 30000 in
private theorem p615 : Good weight ⟨48,29,43394839,88174594⟩ := move_good p584 48

set_option maxRecDepth 30000 in
private theorem p616 : Good weight ⟨48,29,106269557,108326832⟩ := move_good p547 48

set_option maxRecDepth 30000 in
private theorem p617 : Good weight ⟨48,30,48940103,92452201⟩ := move_good p585 48

set_option maxRecDepth 30000 in
private theorem p618 : Good weight ⟨48,31,54721303,96184472⟩ := move_good p586 48

set_option maxRecDepth 30000 in
private theorem p619 : Good weight ⟨48,32,60996880,99425290⟩ := move_good p587 48

set_option maxRecDepth 30000 in
private theorem p620 : Good weight ⟨48,33,41027360,102366589⟩ := move_good p588 48

set_option maxRecDepth 30000 in
private theorem p621 : Good weight ⟨48,34,45061286,104898144⟩ := move_good p589 48

set_option maxRecDepth 30000 in
private theorem p622 : Good weight ⟨48,35,50138016,107064334⟩ := move_good p590 48

set_option maxRecDepth 30000 in
private theorem p623 : Good weight ⟨48,36,56570856,109118019⟩ := move_good p591 48

set_option maxRecDepth 30000 in
private theorem p624 : Good weight ⟨48,11,1796974,56131326⟩ := FourthSuffixBank.Cert.stage48 (11,1796974,56131326) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p625 : Good weight ⟨48,37,56339088,110673440⟩ := by
  have eq : flip weight ⟨48,11,1796974,56131326⟩ = ⟨48,37,56339088,110673440⟩ := by decide +kernel
  exact eq ▸ flip_good p624

set_option maxRecDepth 30000 in
private theorem p626 : Good weight ⟨48,11,1796974,56131326⟩ := join_good p557 p624

set_option maxRecDepth 30000 in
private theorem p627 : Good weight ⟨48,12,3352395,62779097⟩ := join_good p558 p592

set_option maxRecDepth 30000 in
private theorem p628 : Good weight ⟨48,13,5406080,68179956⟩ := join_good p559 p593

set_option maxRecDepth 30000 in
private theorem p629 : Good weight ⟨48,14,7572270,74612796⟩ := join_good p560 p594

set_option maxRecDepth 30000 in
private theorem p630 : Good weight ⟨48,15,10103825,79689526⟩ := join_good p561 p595

set_option maxRecDepth 30000 in
private theorem p631 : Good weight ⟨48,16,13045124,83723452⟩ := join_good p562 p596

set_option maxRecDepth 30000 in
private theorem p632 : Good weight ⟨48,17,16285942,63753932⟩ := join_good p563 p597

set_option maxRecDepth 30000 in
private theorem p633 : Good weight ⟨48,18,20018213,70029509⟩ := join_good p564 p598

set_option maxRecDepth 30000 in
private theorem p634 : Good weight ⟨48,19,24295820,75810709⟩ := join_good p565 p599

set_option maxRecDepth 30000 in
private theorem p635 : Good weight ⟨48,20,5699003,18481255⟩ := join_good p566 p601

set_option maxRecDepth 30000 in
private theorem p636 : Good weight ⟨48,20,28767833,81355973⟩ := join_good p567 p600

set_option maxRecDepth 30000 in
private theorem p637 : Good weight ⟨48,21,7752688,29939832⟩ := join_good p568 p603

set_option maxRecDepth 30000 in
private theorem p638 : Good weight ⟨48,21,34313097,85827986⟩ := join_good p569 p602

set_option maxRecDepth 30000 in
private theorem p639 : Good weight ⟨48,22,9918878,41003323⟩ := join_good p570 p605

set_option maxRecDepth 30000 in
private theorem p640 : Good weight ⟨48,22,9918878,81557466⟩ := join_good p639 p571

set_option maxRecDepth 30000 in
private theorem p641 : Good weight ⟨48,22,9918878,90105593⟩ := join_good p640 p604

set_option maxRecDepth 30000 in
private theorem p642 : Good weight ⟨48,23,12450433,93837864⟩ := join_good p574 p606

set_option maxRecDepth 30000 in
private theorem p643 : Good weight ⟨48,24,15391732,97078682⟩ := join_good p577 p607

set_option maxRecDepth 30000 in
private theorem p644 : Good weight ⟨48,25,18632550,100019981⟩ := join_good p578 p608

set_option maxRecDepth 30000 in
private theorem p645 : Good weight ⟨48,26,22364821,72376117⟩ := join_good p580 p609

set_option maxRecDepth 30000 in
private theorem p646 : Good weight ⟨48,26,22364821,92437328⟩ := join_good p645 p581

set_option maxRecDepth 30000 in
private theorem p647 : Good weight ⟨48,26,22364821,102551536⟩ := join_good p646 p610

set_option maxRecDepth 30000 in
private theorem p648 : Good weight ⟨48,27,26642428,78157317⟩ := join_good p582 p611

set_option maxRecDepth 30000 in
private theorem p649 : Good weight ⟨48,27,82530582,104717726⟩ := join_good p583 p612

set_option maxRecDepth 30000 in
private theorem p650 : Good weight ⟨48,28,31114441,83702581⟩ := join_good p584 p613

set_option maxRecDepth 30000 in
private theorem p651 : Good weight ⟨48,28,93989159,106771411⟩ := join_good p547 p614

set_option maxRecDepth 30000 in
private theorem p652 : Good weight ⟨48,29,36659705,88174594⟩ := join_good p585 p615

set_option maxRecDepth 30000 in
private theorem p653 : Good weight ⟨48,30,42440905,92452201⟩ := join_good p586 p617

set_option maxRecDepth 30000 in
private theorem p654 : Good weight ⟨48,31,48716482,96184472⟩ := join_good p587 p618

set_option maxRecDepth 30000 in
private theorem p655 : Good weight ⟨48,32,28746962,99425290⟩ := join_good p588 p619

set_option maxRecDepth 30000 in
private theorem p656 : Good weight ⟨48,33,32780888,102366589⟩ := join_good p589 p620

set_option maxRecDepth 30000 in
private theorem p657 : Good weight ⟨48,34,37857618,104898144⟩ := join_good p590 p621

set_option maxRecDepth 30000 in
private theorem p658 : Good weight ⟨48,35,44290458,107064334⟩ := join_good p591 p622

set_option maxRecDepth 30000 in
private theorem p659 : Good weight ⟨48,36,49691317,109118019⟩ := join_good p556 p623

set_option maxRecDepth 30000 in
private theorem p660 : Good weight ⟨49,12,15392010,69726362⟩ := move_good p626 49

set_option maxRecDepth 30000 in
private theorem p661 : Good weight ⟨49,13,16947431,76374133⟩ := move_good p627 49

set_option maxRecDepth 30000 in
private theorem p662 : Good weight ⟨49,14,19001116,81774992⟩ := move_good p628 49

set_option maxRecDepth 30000 in
private theorem p663 : Good weight ⟨49,15,21167306,88207832⟩ := move_good p629 49

set_option maxRecDepth 30000 in
private theorem p664 : Good weight ⟨49,16,23698861,93284562⟩ := move_good p630 49

set_option maxRecDepth 30000 in
private theorem p665 : Good weight ⟨49,17,26640160,97318488⟩ := move_good p631 49

set_option maxRecDepth 30000 in
private theorem p666 : Good weight ⟨49,18,29880978,77348968⟩ := move_good p632 49

set_option maxRecDepth 30000 in
private theorem p667 : Good weight ⟨49,19,33613249,83624545⟩ := move_good p633 49

set_option maxRecDepth 30000 in
private theorem p668 : Good weight ⟨49,20,37890856,89405745⟩ := move_good p634 49

set_option maxRecDepth 30000 in
private theorem p669 : Good weight ⟨49,20,17738618,19795893⟩ := move_good p1 49

set_option maxRecDepth 30000 in
private theorem p670 : Good weight ⟨49,21,42362869,94951009⟩ := move_good p636 49

set_option maxRecDepth 30000 in
private theorem p671 : Good weight ⟨49,21,19294039,32076291⟩ := move_good p635 49

set_option maxRecDepth 30000 in
private theorem p672 : Good weight ⟨49,22,47908133,99423022⟩ := move_good p638 49

set_option maxRecDepth 30000 in
private theorem p673 : Good weight ⟨49,23,23513914,103700629⟩ := move_good p641 49

set_option maxRecDepth 30000 in
private theorem p674 : Good weight ⟨49,24,26045469,107432900⟩ := move_good p642 49

set_option maxRecDepth 30000 in
private theorem p675 : Good weight ⟨49,25,28986768,110673718⟩ := move_good p643 49

set_option maxRecDepth 30000 in
private theorem p676 : Good weight ⟨49,26,32227586,113615017⟩ := move_good p644 49

set_option maxRecDepth 30000 in
private theorem p677 : Good weight ⟨49,27,35959857,116146572⟩ := move_good p647 49

set_option maxRecDepth 30000 in
private theorem p678 : Good weight ⟨49,28,40237464,91752353⟩ := move_good p648 49

set_option maxRecDepth 30000 in
private theorem p679 : Good weight ⟨49,28,96125618,118312762⟩ := move_good p649 49

set_option maxRecDepth 30000 in
private theorem p680 : Good weight ⟨49,29,44709477,97297617⟩ := move_good p650 49

set_option maxRecDepth 30000 in
private theorem p681 : Good weight ⟨49,29,107584195,120366447⟩ := move_good p651 49

set_option maxRecDepth 30000 in
private theorem p682 : Good weight ⟨49,30,50254741,101769630⟩ := move_good p652 49

set_option maxRecDepth 30000 in
private theorem p683 : Good weight ⟨49,30,119864593,121921868⟩ := move_good p616 49

set_option maxRecDepth 30000 in
private theorem p684 : Good weight ⟨49,31,56035941,106047237⟩ := move_good p653 49

set_option maxRecDepth 30000 in
private theorem p685 : Good weight ⟨49,32,62311518,109779508⟩ := move_good p654 49

set_option maxRecDepth 30000 in
private theorem p686 : Good weight ⟨49,33,42341998,113020326⟩ := move_good p655 49

set_option maxRecDepth 30000 in
private theorem p687 : Good weight ⟨49,34,46375924,115961625⟩ := move_good p656 49

set_option maxRecDepth 30000 in
private theorem p688 : Good weight ⟨49,35,51452654,118493180⟩ := move_good p657 49

set_option maxRecDepth 30000 in
private theorem p689 : Good weight ⟨49,36,57885494,120659370⟩ := move_good p658 49

set_option maxRecDepth 30000 in
private theorem p690 : Good weight ⟨49,37,63286353,122713055⟩ := move_good p659 49

set_option maxRecDepth 30000 in
private theorem p691 : Good weight ⟨49,11,1796974,61674023⟩ := FourthSuffixBank.Cert.stage49 (11,1796974,61674023) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p692 : Good weight ⟨49,38,64391427,124268476⟩ := by
  have eq : flip weight ⟨49,11,1796974,61674023⟩ = ⟨49,38,64391427,124268476⟩ := by decide +kernel
  exact eq ▸ flip_good p691

set_option maxRecDepth 30000 in
private theorem p693 : Good weight ⟨49,11,1796974,61674023⟩ := join_good p626 p691

set_option maxRecDepth 30000 in
private theorem p694 : Good weight ⟨49,12,3352395,69726362⟩ := join_good p627 p660

set_option maxRecDepth 30000 in
private theorem p695 : Good weight ⟨49,13,5406080,76374133⟩ := join_good p628 p661

set_option maxRecDepth 30000 in
private theorem p696 : Good weight ⟨49,14,7572270,81774992⟩ := join_good p629 p662

set_option maxRecDepth 30000 in
private theorem p697 : Good weight ⟨49,15,10103825,88207832⟩ := join_good p630 p663

set_option maxRecDepth 30000 in
private theorem p698 : Good weight ⟨49,16,13045124,93284562⟩ := join_good p631 p664

set_option maxRecDepth 30000 in
private theorem p699 : Good weight ⟨49,17,16285942,97318488⟩ := join_good p632 p665

set_option maxRecDepth 30000 in
private theorem p700 : Good weight ⟨49,18,20018213,77348968⟩ := join_good p633 p666

set_option maxRecDepth 30000 in
private theorem p701 : Good weight ⟨49,19,24295820,83624545⟩ := join_good p634 p667

set_option maxRecDepth 30000 in
private theorem p702 : Good weight ⟨49,20,5699003,19795893⟩ := join_good p635 p669

set_option maxRecDepth 30000 in
private theorem p703 : Good weight ⟨49,20,28767833,89405745⟩ := join_good p636 p668

set_option maxRecDepth 30000 in
private theorem p704 : Good weight ⟨49,21,7752688,32076291⟩ := join_good p637 p671

set_option maxRecDepth 30000 in
private theorem p705 : Good weight ⟨49,21,34313097,94951009⟩ := join_good p638 p670

set_option maxRecDepth 30000 in
private theorem p706 : Good weight ⟨49,22,9918878,99423022⟩ := join_good p641 p672

set_option maxRecDepth 30000 in
private theorem p707 : Good weight ⟨49,23,12450433,103700629⟩ := join_good p642 p673

set_option maxRecDepth 30000 in
private theorem p708 : Good weight ⟨49,24,15391732,107432900⟩ := join_good p643 p674

set_option maxRecDepth 30000 in
private theorem p709 : Good weight ⟨49,25,18632550,110673718⟩ := join_good p644 p675

set_option maxRecDepth 30000 in
private theorem p710 : Good weight ⟨49,26,22364821,113615017⟩ := join_good p647 p676

set_option maxRecDepth 30000 in
private theorem p711 : Good weight ⟨49,27,26642428,116146572⟩ := join_good p648 p677

set_option maxRecDepth 30000 in
private theorem p712 : Good weight ⟨49,28,31114441,91752353⟩ := join_good p650 p678

set_option maxRecDepth 30000 in
private theorem p713 : Good weight ⟨49,28,93989159,118312762⟩ := join_good p651 p679

set_option maxRecDepth 30000 in
private theorem p714 : Good weight ⟨49,29,36659705,97297617⟩ := join_good p652 p680

set_option maxRecDepth 30000 in
private theorem p715 : Good weight ⟨49,29,106269557,120366447⟩ := join_good p616 p681

set_option maxRecDepth 30000 in
private theorem p716 : Good weight ⟨49,30,42440905,101769630⟩ := join_good p653 p682

set_option maxRecDepth 30000 in
private theorem p717 : Good weight ⟨49,31,48716482,106047237⟩ := join_good p654 p684

set_option maxRecDepth 30000 in
private theorem p718 : Good weight ⟨49,32,28746962,109779508⟩ := join_good p655 p685

set_option maxRecDepth 30000 in
private theorem p719 : Good weight ⟨49,33,32780888,113020326⟩ := join_good p656 p686

set_option maxRecDepth 30000 in
private theorem p720 : Good weight ⟨49,34,37857618,115961625⟩ := join_good p657 p687

set_option maxRecDepth 30000 in
private theorem p721 : Good weight ⟨49,35,44290458,118493180⟩ := join_good p658 p688

set_option maxRecDepth 30000 in
private theorem p722 : Good weight ⟨49,36,49691317,120659370⟩ := join_good p659 p689

set_option maxRecDepth 30000 in
private theorem p723 : Good weight ⟨49,37,56339088,122713055⟩ := join_good p625 p690

set_option maxRecDepth 30000 in
private theorem p724 : Good weight ⟨50,12,15852818,75729867⟩ := move_good p693 50

set_option maxRecDepth 30000 in
private theorem p725 : Good weight ⟨50,13,17408239,83782206⟩ := move_good p694 50

set_option maxRecDepth 30000 in
private theorem p726 : Good weight ⟨50,14,19461924,90429977⟩ := move_good p695 50

set_option maxRecDepth 30000 in
private theorem p727 : Good weight ⟨50,15,21628114,95830836⟩ := move_good p696 50

set_option maxRecDepth 30000 in
private theorem p728 : Good weight ⟨50,16,24159669,102263676⟩ := move_good p697 50

set_option maxRecDepth 30000 in
private theorem p729 : Good weight ⟨50,17,27100968,107340406⟩ := move_good p698 50

set_option maxRecDepth 30000 in
private theorem p730 : Good weight ⟨50,18,30341786,111374332⟩ := move_good p699 50

set_option maxRecDepth 30000 in
private theorem p731 : Good weight ⟨50,19,34074057,91404812⟩ := move_good p700 50

set_option maxRecDepth 30000 in
private theorem p732 : Good weight ⟨50,20,38351664,97680389⟩ := move_good p701 50

set_option maxRecDepth 30000 in
private theorem p733 : Good weight ⟨50,20,18199426,20256701⟩ := move_good p1 50

set_option maxRecDepth 30000 in
private theorem p734 : Good weight ⟨50,21,42823677,103461589⟩ := move_good p703 50

set_option maxRecDepth 30000 in
private theorem p735 : Good weight ⟨50,21,19754847,33851737⟩ := move_good p702 50

set_option maxRecDepth 30000 in
private theorem p736 : Good weight ⟨50,22,48368941,109006853⟩ := move_good p705 50

set_option maxRecDepth 30000 in
private theorem p737 : Good weight ⟨50,23,23974722,113478866⟩ := move_good p706 50

set_option maxRecDepth 30000 in
private theorem p738 : Good weight ⟨50,24,26506277,117756473⟩ := move_good p707 50

set_option maxRecDepth 30000 in
private theorem p739 : Good weight ⟨50,25,29447576,121488744⟩ := move_good p708 50

set_option maxRecDepth 30000 in
private theorem p740 : Good weight ⟨50,26,32688394,124729562⟩ := move_good p709 50

set_option maxRecDepth 30000 in
private theorem p741 : Good weight ⟨50,27,36420665,127670861⟩ := move_good p710 50

set_option maxRecDepth 30000 in
private theorem p742 : Good weight ⟨50,28,40698272,130202416⟩ := move_good p711 50

set_option maxRecDepth 30000 in
private theorem p743 : Good weight ⟨50,29,45170285,105808197⟩ := move_good p712 50

set_option maxRecDepth 30000 in
private theorem p744 : Good weight ⟨50,29,108045003,132368606⟩ := move_good p713 50

set_option maxRecDepth 30000 in
private theorem p745 : Good weight ⟨50,30,50715549,111353461⟩ := move_good p714 50

set_option maxRecDepth 30000 in
private theorem p746 : Good weight ⟨50,30,120325401,134422291⟩ := move_good p715 50

set_option maxRecDepth 30000 in
private theorem p747 : Good weight ⟨50,31,56496749,115825474⟩ := move_good p716 50

set_option maxRecDepth 30000 in
private theorem p748 : Good weight ⟨50,31,133920437,135977712⟩ := move_good p683 50

set_option maxRecDepth 30000 in
private theorem p749 : Good weight ⟨50,32,62772326,120103081⟩ := move_good p717 50

set_option maxRecDepth 30000 in
private theorem p750 : Good weight ⟨50,33,42802806,123835352⟩ := move_good p718 50

set_option maxRecDepth 30000 in
private theorem p751 : Good weight ⟨50,34,46836732,127076170⟩ := move_good p719 50

set_option maxRecDepth 30000 in
private theorem p752 : Good weight ⟨50,35,51913462,130017469⟩ := move_good p720 50

set_option maxRecDepth 30000 in
private theorem p753 : Good weight ⟨50,36,58346302,132549024⟩ := move_good p721 50

set_option maxRecDepth 30000 in
private theorem p754 : Good weight ⟨50,37,63747161,134715214⟩ := move_good p722 50

set_option maxRecDepth 30000 in
private theorem p755 : Good weight ⟨50,38,70394932,136768899⟩ := move_good p723 50

set_option maxRecDepth 30000 in
private theorem p756 : Good weight ⟨50,11,1796974,68253019⟩ := FourthSuffixBank.Cert.stage50 (11,1796974,68253019) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p757 : Good weight ⟨50,39,71868275,138324320⟩ := by
  have eq : flip weight ⟨50,11,1796974,68253019⟩ = ⟨50,39,71868275,138324320⟩ := by decide +kernel
  exact eq ▸ flip_good p756

set_option maxRecDepth 30000 in
private theorem p758 : Good weight ⟨50,11,1796974,68253019⟩ := join_good p693 p756

set_option maxRecDepth 30000 in
private theorem p759 : Good weight ⟨50,12,3352395,75729867⟩ := join_good p694 p724

set_option maxRecDepth 30000 in
private theorem p760 : Good weight ⟨50,13,5406080,83782206⟩ := join_good p695 p725

set_option maxRecDepth 30000 in
private theorem p761 : Good weight ⟨50,14,7572270,90429977⟩ := join_good p696 p726

set_option maxRecDepth 30000 in
private theorem p762 : Good weight ⟨50,15,10103825,95830836⟩ := join_good p697 p727

set_option maxRecDepth 30000 in
private theorem p763 : Good weight ⟨50,16,13045124,102263676⟩ := join_good p698 p728

set_option maxRecDepth 30000 in
private theorem p764 : Good weight ⟨50,17,16285942,107340406⟩ := join_good p699 p729

set_option maxRecDepth 30000 in
private theorem p765 : Good weight ⟨50,18,20018213,111374332⟩ := join_good p700 p730

set_option maxRecDepth 30000 in
private theorem p766 : Good weight ⟨50,19,24295820,91404812⟩ := join_good p701 p731

set_option maxRecDepth 30000 in
private theorem p767 : Good weight ⟨50,20,5699003,20256701⟩ := join_good p702 p733

set_option maxRecDepth 30000 in
private theorem p768 : Good weight ⟨50,20,28767833,97680389⟩ := join_good p703 p732

set_option maxRecDepth 30000 in
private theorem p769 : Good weight ⟨50,21,7752688,33851737⟩ := join_good p704 p735

set_option maxRecDepth 30000 in
private theorem p770 : Good weight ⟨50,21,34313097,103461589⟩ := join_good p705 p734

set_option maxRecDepth 30000 in
private theorem p771 : Good weight ⟨50,22,9918878,109006853⟩ := join_good p706 p736

set_option maxRecDepth 30000 in
private theorem p772 : Good weight ⟨50,23,12450433,113478866⟩ := join_good p707 p737

set_option maxRecDepth 30000 in
private theorem p773 : Good weight ⟨50,24,15391732,117756473⟩ := join_good p708 p738

set_option maxRecDepth 30000 in
private theorem p774 : Good weight ⟨50,25,18632550,121488744⟩ := join_good p709 p739

set_option maxRecDepth 30000 in
private theorem p775 : Good weight ⟨50,26,22364821,124729562⟩ := join_good p710 p740

set_option maxRecDepth 30000 in
private theorem p776 : Good weight ⟨50,27,26642428,127670861⟩ := join_good p711 p741

set_option maxRecDepth 30000 in
private theorem p777 : Good weight ⟨50,28,31114441,130202416⟩ := join_good p712 p742

set_option maxRecDepth 30000 in
private theorem p778 : Good weight ⟨50,29,36659705,105808197⟩ := join_good p714 p743

set_option maxRecDepth 30000 in
private theorem p779 : Good weight ⟨50,29,106269557,132368606⟩ := join_good p715 p744

set_option maxRecDepth 30000 in
private theorem p780 : Good weight ⟨50,30,42440905,111353461⟩ := join_good p716 p745

set_option maxRecDepth 30000 in
private theorem p781 : Good weight ⟨50,30,119864593,134422291⟩ := join_good p683 p746

set_option maxRecDepth 30000 in
private theorem p782 : Good weight ⟨50,31,48716482,115825474⟩ := join_good p717 p747

set_option maxRecDepth 30000 in
private theorem p783 : Good weight ⟨50,32,28746962,120103081⟩ := join_good p718 p749

set_option maxRecDepth 30000 in
private theorem p784 : Good weight ⟨50,33,32780888,123835352⟩ := join_good p719 p750

set_option maxRecDepth 30000 in
private theorem p785 : Good weight ⟨50,34,37857618,127076170⟩ := join_good p720 p751

set_option maxRecDepth 30000 in
private theorem p786 : Good weight ⟨50,35,44290458,130017469⟩ := join_good p721 p752

set_option maxRecDepth 30000 in
private theorem p787 : Good weight ⟨50,36,49691317,132549024⟩ := join_good p722 p753

set_option maxRecDepth 30000 in
private theorem p788 : Good weight ⟨50,37,56339088,134715214⟩ := join_good p723 p754

set_option maxRecDepth 30000 in
private theorem p789 : Good weight ⟨50,38,64391427,136768899⟩ := join_good p692 p755

set_option maxRecDepth 30000 in
private theorem p790 : Good weight ⟨51,12,18334999,84791044⟩ := move_good p758 51

set_option maxRecDepth 30000 in
private theorem p791 : Good weight ⟨51,13,19890420,92267892⟩ := move_good p759 51

set_option maxRecDepth 30000 in
private theorem p792 : Good weight ⟨51,14,21944105,100320231⟩ := move_good p760 51

set_option maxRecDepth 30000 in
private theorem p793 : Good weight ⟨51,15,24110295,106968002⟩ := move_good p761 51

set_option maxRecDepth 30000 in
private theorem p794 : Good weight ⟨51,16,26641850,112368861⟩ := move_good p762 51

set_option maxRecDepth 30000 in
private theorem p795 : Good weight ⟨51,17,29583149,118801701⟩ := move_good p763 51

set_option maxRecDepth 30000 in
private theorem p796 : Good weight ⟨51,18,32823967,123878431⟩ := move_good p764 51

set_option maxRecDepth 30000 in
private theorem p797 : Good weight ⟨51,19,36556238,127912357⟩ := move_good p765 51

set_option maxRecDepth 30000 in
private theorem p798 : Good weight ⟨51,20,40833845,107942837⟩ := move_good p766 51

set_option maxRecDepth 30000 in
private theorem p799 : Good weight ⟨51,21,45305858,114218414⟩ := move_good p768 51

set_option maxRecDepth 30000 in
private theorem p800 : Good weight ⟨51,21,22237028,36794726⟩ := move_good p767 51

set_option maxRecDepth 30000 in
private theorem p801 : Good weight ⟨51,22,50851122,119999614⟩ := move_good p770 51

set_option maxRecDepth 30000 in
private theorem p802 : Good weight ⟨51,23,26456903,125544878⟩ := move_good p771 51

set_option maxRecDepth 30000 in
private theorem p803 : Good weight ⟨51,24,28988458,130016891⟩ := move_good p772 51

set_option maxRecDepth 30000 in
private theorem p804 : Good weight ⟨51,25,31929757,134294498⟩ := move_good p773 51

set_option maxRecDepth 30000 in
private theorem p805 : Good weight ⟨51,26,35170575,138026769⟩ := move_good p774 51

set_option maxRecDepth 30000 in
private theorem p806 : Good weight ⟨51,27,38902846,141267587⟩ := move_good p775 51

set_option maxRecDepth 30000 in
private theorem p807 : Good weight ⟨51,28,43180453,144208886⟩ := move_good p776 51

set_option maxRecDepth 30000 in
private theorem p808 : Good weight ⟨51,29,47652466,146740441⟩ := move_good p777 51

set_option maxRecDepth 30000 in
private theorem p809 : Good weight ⟨51,30,53197730,122346222⟩ := move_good p778 51

set_option maxRecDepth 30000 in
private theorem p810 : Good weight ⟨51,30,122807582,148906631⟩ := move_good p779 51

set_option maxRecDepth 30000 in
private theorem p811 : Good weight ⟨51,31,58978930,127891486⟩ := move_good p780 51

set_option maxRecDepth 30000 in
private theorem p812 : Good weight ⟨51,32,65254507,132363499⟩ := move_good p782 51

set_option maxRecDepth 30000 in
private theorem p813 : Good weight ⟨51,32,150458462,152515737⟩ := move_good p748 51

set_option maxRecDepth 30000 in
private theorem p814 : Good weight ⟨51,33,45284987,136641106⟩ := move_good p783 51

set_option maxRecDepth 30000 in
private theorem p815 : Good weight ⟨51,34,49318913,140373377⟩ := move_good p784 51

set_option maxRecDepth 30000 in
private theorem p816 : Good weight ⟨51,35,54395643,143614195⟩ := move_good p785 51

set_option maxRecDepth 30000 in
private theorem p817 : Good weight ⟨51,36,60828483,146555494⟩ := move_good p786 51

set_option maxRecDepth 30000 in
private theorem p818 : Good weight ⟨51,37,66229342,149087049⟩ := move_good p787 51

set_option maxRecDepth 30000 in
private theorem p819 : Good weight ⟨51,38,72877113,151253239⟩ := move_good p788 51

set_option maxRecDepth 30000 in
private theorem p820 : Good weight ⟨51,39,80929452,153306924⟩ := move_good p789 51

set_option maxRecDepth 30000 in
private theorem p821 : Good weight ⟨51,11,1796974,75850871⟩ := FourthSuffixBank.Cert.stage51 (11,1796974,75850871) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p822 : Good weight ⟨51,40,80808448,154862345⟩ := by
  have eq : flip weight ⟨51,11,1796974,75850871⟩ = ⟨51,40,80808448,154862345⟩ := by decide +kernel
  exact eq ▸ flip_good p821

set_option maxRecDepth 30000 in
private theorem p823 : Good weight ⟨51,11,1796974,75850871⟩ := join_good p758 p821

set_option maxRecDepth 30000 in
private theorem p824 : Good weight ⟨51,12,3352395,84791044⟩ := join_good p759 p790

set_option maxRecDepth 30000 in
private theorem p825 : Good weight ⟨51,13,5406080,92267892⟩ := join_good p760 p791

set_option maxRecDepth 30000 in
private theorem p826 : Good weight ⟨51,14,7572270,100320231⟩ := join_good p761 p792

set_option maxRecDepth 30000 in
private theorem p827 : Good weight ⟨51,15,10103825,106968002⟩ := join_good p762 p793

set_option maxRecDepth 30000 in
private theorem p828 : Good weight ⟨51,16,13045124,112368861⟩ := join_good p763 p794

set_option maxRecDepth 30000 in
private theorem p829 : Good weight ⟨51,17,16285942,118801701⟩ := join_good p764 p795

set_option maxRecDepth 30000 in
private theorem p830 : Good weight ⟨51,18,20018213,123878431⟩ := join_good p765 p796

set_option maxRecDepth 30000 in
private theorem p831 : Good weight ⟨51,19,24295820,127912357⟩ := join_good p766 p797

set_option maxRecDepth 30000 in
private theorem p832 : Good weight ⟨51,20,28767833,107942837⟩ := join_good p768 p798

set_option maxRecDepth 30000 in
private theorem p833 : Good weight ⟨51,21,7752688,36794726⟩ := join_good p769 p800

set_option maxRecDepth 30000 in
private theorem p834 : Good weight ⟨51,21,7752688,103461589⟩ := join_good p833 p770

set_option maxRecDepth 30000 in
private theorem p835 : Good weight ⟨51,21,7752688,114218414⟩ := join_good p834 p799

set_option maxRecDepth 30000 in
private theorem p836 : Good weight ⟨51,22,9918878,119999614⟩ := join_good p771 p801

set_option maxRecDepth 30000 in
private theorem p837 : Good weight ⟨51,23,12450433,125544878⟩ := join_good p772 p802

set_option maxRecDepth 30000 in
private theorem p838 : Good weight ⟨51,24,15391732,130016891⟩ := join_good p773 p803

set_option maxRecDepth 30000 in
private theorem p839 : Good weight ⟨51,25,18632550,134294498⟩ := join_good p774 p804

set_option maxRecDepth 30000 in
private theorem p840 : Good weight ⟨51,26,22364821,138026769⟩ := join_good p775 p805

set_option maxRecDepth 30000 in
private theorem p841 : Good weight ⟨51,27,26642428,141267587⟩ := join_good p776 p806

set_option maxRecDepth 30000 in
private theorem p842 : Good weight ⟨51,28,31114441,144208886⟩ := join_good p777 p807

set_option maxRecDepth 30000 in
private theorem p843 : Good weight ⟨51,29,36659705,146740441⟩ := join_good p778 p808

set_option maxRecDepth 30000 in
private theorem p844 : Good weight ⟨51,30,42440905,122346222⟩ := join_good p780 p809

set_option maxRecDepth 30000 in
private theorem p845 : Good weight ⟨51,30,42440905,134422291⟩ := join_good p844 p781

set_option maxRecDepth 30000 in
private theorem p846 : Good weight ⟨51,30,42440905,148906631⟩ := join_good p845 p810

set_option maxRecDepth 30000 in
private theorem p847 : Good weight ⟨51,31,48716482,127891486⟩ := join_good p782 p811

set_option maxRecDepth 30000 in
private theorem p848 : Good weight ⟨51,32,28746962,132363499⟩ := join_good p783 p812

set_option maxRecDepth 30000 in
private theorem p849 : Good weight ⟨51,33,32780888,136641106⟩ := join_good p784 p814

set_option maxRecDepth 30000 in
private theorem p850 : Good weight ⟨51,34,37857618,140373377⟩ := join_good p785 p815

set_option maxRecDepth 30000 in
private theorem p851 : Good weight ⟨51,35,44290458,143614195⟩ := join_good p786 p816

set_option maxRecDepth 30000 in
private theorem p852 : Good weight ⟨51,36,49691317,146555494⟩ := join_good p787 p817

set_option maxRecDepth 30000 in
private theorem p853 : Good weight ⟨51,37,56339088,149087049⟩ := join_good p788 p818

set_option maxRecDepth 30000 in
private theorem p854 : Good weight ⟨51,38,64391427,151253239⟩ := join_good p789 p819

set_option maxRecDepth 30000 in
private theorem p855 : Good weight ⟨51,39,71868275,153306924⟩ := join_good p757 p820

set_option maxRecDepth 30000 in
private theorem p856 : Good weight ⟨52,12,19973934,94027831⟩ := move_good p823 52

set_option maxRecDepth 30000 in
private theorem p857 : Good weight ⟨52,13,21529355,102968004⟩ := move_good p824 52

set_option maxRecDepth 30000 in
private theorem p858 : Good weight ⟨52,14,23583040,110444852⟩ := move_good p825 52

set_option maxRecDepth 30000 in
private theorem p859 : Good weight ⟨52,15,25749230,118497191⟩ := move_good p826 52

set_option maxRecDepth 30000 in
private theorem p860 : Good weight ⟨52,16,28280785,125144962⟩ := move_good p827 52

set_option maxRecDepth 30000 in
private theorem p861 : Good weight ⟨52,17,31222084,130545821⟩ := move_good p828 52

set_option maxRecDepth 30000 in
private theorem p862 : Good weight ⟨52,18,34462902,136978661⟩ := move_good p829 52

set_option maxRecDepth 30000 in
private theorem p863 : Good weight ⟨52,19,38195173,142055391⟩ := move_good p830 52

set_option maxRecDepth 30000 in
private theorem p864 : Good weight ⟨52,20,42472780,146089317⟩ := move_good p831 52

set_option maxRecDepth 30000 in
private theorem p865 : Good weight ⟨52,21,46944793,126119797⟩ := move_good p832 52

set_option maxRecDepth 30000 in
private theorem p866 : Good weight ⟨52,22,25929648,132395374⟩ := move_good p835 52

set_option maxRecDepth 30000 in
private theorem p867 : Good weight ⟨52,23,28095838,138176574⟩ := move_good p836 52

set_option maxRecDepth 30000 in
private theorem p868 : Good weight ⟨52,24,30627393,143721838⟩ := move_good p837 52

set_option maxRecDepth 30000 in
private theorem p869 : Good weight ⟨52,25,33568692,148193851⟩ := move_good p838 52

set_option maxRecDepth 30000 in
private theorem p870 : Good weight ⟨52,26,36809510,152471458⟩ := move_good p839 52

set_option maxRecDepth 30000 in
private theorem p871 : Good weight ⟨52,27,40541781,156203729⟩ := move_good p840 52

set_option maxRecDepth 30000 in
private theorem p872 : Good weight ⟨52,28,44819388,159444547⟩ := move_good p841 52

set_option maxRecDepth 30000 in
private theorem p873 : Good weight ⟨52,29,49291401,162385846⟩ := move_good p842 52

set_option maxRecDepth 30000 in
private theorem p874 : Good weight ⟨52,30,54836665,164917401⟩ := move_good p843 52

set_option maxRecDepth 30000 in
private theorem p875 : Good weight ⟨52,31,60617865,167083591⟩ := move_good p846 52

set_option maxRecDepth 30000 in
private theorem p876 : Good weight ⟨52,32,66893442,146068446⟩ := move_good p847 52

set_option maxRecDepth 30000 in
private theorem p877 : Good weight ⟨52,33,46923922,150540459⟩ := move_good p848 52

set_option maxRecDepth 30000 in
private theorem p878 : Good weight ⟨52,33,168635422,170692697⟩ := move_good p813 52

set_option maxRecDepth 30000 in
private theorem p879 : Good weight ⟨52,34,50957848,154818066⟩ := move_good p849 52

set_option maxRecDepth 30000 in
private theorem p880 : Good weight ⟨52,35,56034578,158550337⟩ := move_good p850 52

set_option maxRecDepth 30000 in
private theorem p881 : Good weight ⟨52,36,62467418,161791155⟩ := move_good p851 52

set_option maxRecDepth 30000 in
private theorem p882 : Good weight ⟨52,37,67868277,164732454⟩ := move_good p852 52

set_option maxRecDepth 30000 in
private theorem p883 : Good weight ⟨52,38,74516048,167264009⟩ := move_good p853 52

set_option maxRecDepth 30000 in
private theorem p884 : Good weight ⟨52,39,82568387,169430199⟩ := move_good p854 52

set_option maxRecDepth 30000 in
private theorem p885 : Good weight ⟨52,40,90045235,171483884⟩ := move_good p855 52

set_option maxRecDepth 30000 in
private theorem p886 : Good weight ⟨52,11,1796974,82183027⟩ := FourthSuffixBank.Cert.stage52 (11,1796974,82183027) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p887 : Good weight ⟨52,41,92653252,173039305⟩ := by
  have eq : flip weight ⟨52,11,1796974,82183027⟩ = ⟨52,41,92653252,173039305⟩ := by decide +kernel
  exact eq ▸ flip_good p886

set_option maxRecDepth 30000 in
private theorem p888 : Good weight ⟨52,11,1796974,82183027⟩ := join_good p823 p886

set_option maxRecDepth 30000 in
private theorem p889 : Good weight ⟨52,12,3352395,94027831⟩ := join_good p824 p856

set_option maxRecDepth 30000 in
private theorem p890 : Good weight ⟨52,13,5406080,102968004⟩ := join_good p825 p857

set_option maxRecDepth 30000 in
private theorem p891 : Good weight ⟨52,14,7572270,110444852⟩ := join_good p826 p858

set_option maxRecDepth 30000 in
private theorem p892 : Good weight ⟨52,15,10103825,118497191⟩ := join_good p827 p859

set_option maxRecDepth 30000 in
private theorem p893 : Good weight ⟨52,16,13045124,125144962⟩ := join_good p828 p860

set_option maxRecDepth 30000 in
private theorem p894 : Good weight ⟨52,17,16285942,130545821⟩ := join_good p829 p861

set_option maxRecDepth 30000 in
private theorem p895 : Good weight ⟨52,18,20018213,136978661⟩ := join_good p830 p862

set_option maxRecDepth 30000 in
private theorem p896 : Good weight ⟨52,19,24295820,142055391⟩ := join_good p831 p863

set_option maxRecDepth 30000 in
private theorem p897 : Good weight ⟨52,20,28767833,146089317⟩ := join_good p832 p864

set_option maxRecDepth 30000 in
private theorem p898 : Good weight ⟨52,21,7752688,126119797⟩ := join_good p835 p865

set_option maxRecDepth 30000 in
private theorem p899 : Good weight ⟨52,22,9918878,132395374⟩ := join_good p836 p866

set_option maxRecDepth 30000 in
private theorem p900 : Good weight ⟨52,23,12450433,138176574⟩ := join_good p837 p867

set_option maxRecDepth 30000 in
private theorem p901 : Good weight ⟨52,24,15391732,143721838⟩ := join_good p838 p868

set_option maxRecDepth 30000 in
private theorem p902 : Good weight ⟨52,25,18632550,148193851⟩ := join_good p839 p869

set_option maxRecDepth 30000 in
private theorem p903 : Good weight ⟨52,26,22364821,152471458⟩ := join_good p840 p870

set_option maxRecDepth 30000 in
private theorem p904 : Good weight ⟨52,27,26642428,156203729⟩ := join_good p841 p871

set_option maxRecDepth 30000 in
private theorem p905 : Good weight ⟨52,28,31114441,159444547⟩ := join_good p842 p872

set_option maxRecDepth 30000 in
private theorem p906 : Good weight ⟨52,29,36659705,162385846⟩ := join_good p843 p873

set_option maxRecDepth 30000 in
private theorem p907 : Good weight ⟨52,30,42440905,164917401⟩ := join_good p846 p874

set_option maxRecDepth 30000 in
private theorem p908 : Good weight ⟨52,31,48716482,167083591⟩ := join_good p847 p875

set_option maxRecDepth 30000 in
private theorem p909 : Good weight ⟨52,32,28746962,146068446⟩ := join_good p848 p876

set_option maxRecDepth 30000 in
private theorem p910 : Good weight ⟨52,33,32780888,150540459⟩ := join_good p849 p877

set_option maxRecDepth 30000 in
private theorem p911 : Good weight ⟨52,34,37857618,154818066⟩ := join_good p850 p879

set_option maxRecDepth 30000 in
private theorem p912 : Good weight ⟨52,35,44290458,158550337⟩ := join_good p851 p880

set_option maxRecDepth 30000 in
private theorem p913 : Good weight ⟨52,36,49691317,161791155⟩ := join_good p852 p881

set_option maxRecDepth 30000 in
private theorem p914 : Good weight ⟨52,37,56339088,164732454⟩ := join_good p853 p882

set_option maxRecDepth 30000 in
private theorem p915 : Good weight ⟨52,38,64391427,167264009⟩ := join_good p854 p883

set_option maxRecDepth 30000 in
private theorem p916 : Good weight ⟨52,39,71868275,169430199⟩ := join_good p855 p884

set_option maxRecDepth 30000 in
private theorem p917 : Good weight ⟨52,40,80808448,171483884⟩ := join_good p822 p885

set_option maxRecDepth 30000 in
private theorem p918 : Good weight ⟨53,12,21731768,102117821⟩ := move_good p888 53

set_option maxRecDepth 30000 in
private theorem p919 : Good weight ⟨53,13,23287189,113962625⟩ := move_good p889 53

set_option maxRecDepth 30000 in
private theorem p920 : Good weight ⟨53,14,25340874,122902798⟩ := move_good p890 53

set_option maxRecDepth 30000 in
private theorem p921 : Good weight ⟨53,15,27507064,130379646⟩ := move_good p891 53

set_option maxRecDepth 30000 in
private theorem p922 : Good weight ⟨53,16,30038619,138431985⟩ := move_good p892 53

set_option maxRecDepth 30000 in
private theorem p923 : Good weight ⟨53,17,32979918,145079756⟩ := move_good p893 53

set_option maxRecDepth 30000 in
private theorem p924 : Good weight ⟨53,18,36220736,150480615⟩ := move_good p894 53

set_option maxRecDepth 30000 in
private theorem p925 : Good weight ⟨53,19,39953007,156913455⟩ := move_good p895 53

set_option maxRecDepth 30000 in
private theorem p926 : Good weight ⟨53,20,44230614,161990185⟩ := move_good p896 53

set_option maxRecDepth 30000 in
private theorem p927 : Good weight ⟨53,21,48702627,166024111⟩ := move_good p897 53

set_option maxRecDepth 30000 in
private theorem p928 : Good weight ⟨53,22,27687482,146054591⟩ := move_good p898 53

set_option maxRecDepth 30000 in
private theorem p929 : Good weight ⟨53,23,29853672,152330168⟩ := move_good p899 53

set_option maxRecDepth 30000 in
private theorem p930 : Good weight ⟨53,24,32385227,158111368⟩ := move_good p900 53

set_option maxRecDepth 30000 in
private theorem p931 : Good weight ⟨53,25,35326526,163656632⟩ := move_good p901 53

set_option maxRecDepth 30000 in
private theorem p932 : Good weight ⟨53,26,38567344,168128645⟩ := move_good p902 53

set_option maxRecDepth 30000 in
private theorem p933 : Good weight ⟨53,27,42299615,172406252⟩ := move_good p903 53

set_option maxRecDepth 30000 in
private theorem p934 : Good weight ⟨53,28,46577222,176138523⟩ := move_good p904 53

set_option maxRecDepth 30000 in
private theorem p935 : Good weight ⟨53,29,51049235,179379341⟩ := move_good p905 53

set_option maxRecDepth 30000 in
private theorem p936 : Good weight ⟨53,30,56594499,182320640⟩ := move_good p906 53

set_option maxRecDepth 30000 in
private theorem p937 : Good weight ⟨53,31,62375699,184852195⟩ := move_good p907 53

set_option maxRecDepth 30000 in
private theorem p938 : Good weight ⟨53,32,68651276,187018385⟩ := move_good p908 53

set_option maxRecDepth 30000 in
private theorem p939 : Good weight ⟨53,33,48681756,166003240⟩ := move_good p909 53

set_option maxRecDepth 30000 in
private theorem p940 : Good weight ⟨53,34,52715682,170475253⟩ := move_good p910 53

set_option maxRecDepth 30000 in
private theorem p941 : Good weight ⟨53,34,188570216,190627491⟩ := move_good p878 53

set_option maxRecDepth 30000 in
private theorem p942 : Good weight ⟨53,35,57792412,174752860⟩ := move_good p911 53

set_option maxRecDepth 30000 in
private theorem p943 : Good weight ⟨53,36,64225252,178485131⟩ := move_good p912 53

set_option maxRecDepth 30000 in
private theorem p944 : Good weight ⟨53,37,69626111,181725949⟩ := move_good p913 53

set_option maxRecDepth 30000 in
private theorem p945 : Good weight ⟨53,38,76273882,184667248⟩ := move_good p914 53

set_option maxRecDepth 30000 in
private theorem p946 : Good weight ⟨53,39,84326221,187198803⟩ := move_good p915 53

set_option maxRecDepth 30000 in
private theorem p947 : Good weight ⟨53,40,91803069,189364993⟩ := move_good p916 53

set_option maxRecDepth 30000 in
private theorem p948 : Good weight ⟨53,41,100743242,191418678⟩ := move_good p917 53

set_option maxRecDepth 30000 in
private theorem p949 : Good weight ⟨53,11,1796974,93053469⟩ := FourthSuffixBank.Cert.stage53 (11,1796974,93053469) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p950 : Good weight ⟨53,42,101717604,192974099⟩ := by
  have eq : flip weight ⟨53,11,1796974,93053469⟩ = ⟨53,42,101717604,192974099⟩ := by decide +kernel
  exact eq ▸ flip_good p949

set_option maxRecDepth 30000 in
private theorem p951 : Good weight ⟨53,11,1796974,93053469⟩ := join_good p888 p949

set_option maxRecDepth 30000 in
private theorem p952 : Good weight ⟨53,12,3352395,102117821⟩ := join_good p889 p918

set_option maxRecDepth 30000 in
private theorem p953 : Good weight ⟨53,13,5406080,113962625⟩ := join_good p890 p919

set_option maxRecDepth 30000 in
private theorem p954 : Good weight ⟨53,14,7572270,122902798⟩ := join_good p891 p920

set_option maxRecDepth 30000 in
private theorem p955 : Good weight ⟨53,15,10103825,130379646⟩ := join_good p892 p921

set_option maxRecDepth 30000 in
private theorem p956 : Good weight ⟨53,16,13045124,138431985⟩ := join_good p893 p922

set_option maxRecDepth 30000 in
private theorem p957 : Good weight ⟨53,17,16285942,145079756⟩ := join_good p894 p923

set_option maxRecDepth 30000 in
private theorem p958 : Good weight ⟨53,18,20018213,150480615⟩ := join_good p895 p924

set_option maxRecDepth 30000 in
private theorem p959 : Good weight ⟨53,19,24295820,156913455⟩ := join_good p896 p925

set_option maxRecDepth 30000 in
private theorem p960 : Good weight ⟨53,20,28767833,161990185⟩ := join_good p897 p926

set_option maxRecDepth 30000 in
private theorem p961 : Good weight ⟨53,21,7752688,166024111⟩ := join_good p898 p927

set_option maxRecDepth 30000 in
private theorem p962 : Good weight ⟨53,22,9918878,146054591⟩ := join_good p899 p928

set_option maxRecDepth 30000 in
private theorem p963 : Good weight ⟨53,23,12450433,152330168⟩ := join_good p900 p929

set_option maxRecDepth 30000 in
private theorem p964 : Good weight ⟨53,24,15391732,158111368⟩ := join_good p901 p930

set_option maxRecDepth 30000 in
private theorem p965 : Good weight ⟨53,25,18632550,163656632⟩ := join_good p902 p931

set_option maxRecDepth 30000 in
private theorem p966 : Good weight ⟨53,26,22364821,168128645⟩ := join_good p903 p932

set_option maxRecDepth 30000 in
private theorem p967 : Good weight ⟨53,27,26642428,172406252⟩ := join_good p904 p933

set_option maxRecDepth 30000 in
private theorem p968 : Good weight ⟨53,28,31114441,176138523⟩ := join_good p905 p934

set_option maxRecDepth 30000 in
private theorem p969 : Good weight ⟨53,29,36659705,179379341⟩ := join_good p906 p935

set_option maxRecDepth 30000 in
private theorem p970 : Good weight ⟨53,30,42440905,182320640⟩ := join_good p907 p936

set_option maxRecDepth 30000 in
private theorem p971 : Good weight ⟨53,31,48716482,184852195⟩ := join_good p908 p937

set_option maxRecDepth 30000 in
private theorem p972 : Good weight ⟨53,32,28746962,187018385⟩ := join_good p909 p938

set_option maxRecDepth 30000 in
private theorem p973 : Good weight ⟨53,33,32780888,166003240⟩ := join_good p910 p939

set_option maxRecDepth 30000 in
private theorem p974 : Good weight ⟨53,34,37857618,170475253⟩ := join_good p911 p940

set_option maxRecDepth 30000 in
private theorem p975 : Good weight ⟨53,35,44290458,174752860⟩ := join_good p912 p942

set_option maxRecDepth 30000 in
private theorem p976 : Good weight ⟨53,36,49691317,178485131⟩ := join_good p913 p943

set_option maxRecDepth 30000 in
private theorem p977 : Good weight ⟨53,37,56339088,181725949⟩ := join_good p914 p944

set_option maxRecDepth 30000 in
private theorem p978 : Good weight ⟨53,38,64391427,184667248⟩ := join_good p915 p945

set_option maxRecDepth 30000 in
private theorem p979 : Good weight ⟨53,39,71868275,187198803⟩ := join_good p916 p946

set_option maxRecDepth 30000 in
private theorem p980 : Good weight ⟨53,40,80808448,189364993⟩ := join_good p917 p947

set_option maxRecDepth 30000 in
private theorem p981 : Good weight ⟨53,41,92653252,191418678⟩ := join_good p887 p948

set_option maxRecDepth 30000 in
private theorem p982 : Good weight ⟨54,12,23614117,114870612⟩ := move_good p951 54

set_option maxRecDepth 30000 in
private theorem p983 : Good weight ⟨54,13,25169538,123934964⟩ := move_good p952 54

set_option maxRecDepth 30000 in
private theorem p984 : Good weight ⟨54,14,27223223,135779768⟩ := move_good p953 54

set_option maxRecDepth 30000 in
private theorem p985 : Good weight ⟨54,15,29389413,144719941⟩ := move_good p954 54

set_option maxRecDepth 30000 in
private theorem p986 : Good weight ⟨54,16,31920968,152196789⟩ := move_good p955 54

set_option maxRecDepth 30000 in
private theorem p987 : Good weight ⟨54,17,34862267,160249128⟩ := move_good p956 54

set_option maxRecDepth 30000 in
private theorem p988 : Good weight ⟨54,18,38103085,166896899⟩ := move_good p957 54

set_option maxRecDepth 30000 in
private theorem p989 : Good weight ⟨54,19,41835356,172297758⟩ := move_good p958 54

set_option maxRecDepth 30000 in
private theorem p990 : Good weight ⟨54,20,46112963,178730598⟩ := move_good p959 54

set_option maxRecDepth 30000 in
private theorem p991 : Good weight ⟨54,21,50584976,183807328⟩ := move_good p960 54

set_option maxRecDepth 30000 in
private theorem p992 : Good weight ⟨54,22,29569831,187841254⟩ := move_good p961 54

set_option maxRecDepth 30000 in
private theorem p993 : Good weight ⟨54,23,31736021,167871734⟩ := move_good p962 54

set_option maxRecDepth 30000 in
private theorem p994 : Good weight ⟨54,24,34267576,174147311⟩ := move_good p963 54

set_option maxRecDepth 30000 in
private theorem p995 : Good weight ⟨54,25,37208875,179928511⟩ := move_good p964 54

set_option maxRecDepth 30000 in
private theorem p996 : Good weight ⟨54,26,40449693,185473775⟩ := move_good p965 54

set_option maxRecDepth 30000 in
private theorem p997 : Good weight ⟨54,27,44181964,189945788⟩ := move_good p966 54

set_option maxRecDepth 30000 in
private theorem p998 : Good weight ⟨54,28,48459571,194223395⟩ := move_good p967 54

set_option maxRecDepth 30000 in
private theorem p999 : Good weight ⟨54,29,52931584,197955666⟩ := move_good p968 54

set_option maxRecDepth 30000 in
private theorem p1000 : Good weight ⟨54,30,58476848,201196484⟩ := move_good p969 54

set_option maxRecDepth 30000 in
private theorem p1001 : Good weight ⟨54,31,64258048,204137783⟩ := move_good p970 54

set_option maxRecDepth 30000 in
private theorem p1002 : Good weight ⟨54,32,70533625,206669338⟩ := move_good p971 54

set_option maxRecDepth 30000 in
private theorem p1003 : Good weight ⟨54,33,50564105,208835528⟩ := move_good p972 54

set_option maxRecDepth 30000 in
private theorem p1004 : Good weight ⟨54,34,54598031,187820383⟩ := move_good p973 54

set_option maxRecDepth 30000 in
private theorem p1005 : Good weight ⟨54,35,59674761,192292396⟩ := move_good p974 54

set_option maxRecDepth 30000 in
private theorem p1006 : Good weight ⟨54,35,210387359,212444634⟩ := move_good p941 54

set_option maxRecDepth 30000 in
private theorem p1007 : Good weight ⟨54,36,66107601,196570003⟩ := move_good p975 54

set_option maxRecDepth 30000 in
private theorem p1008 : Good weight ⟨54,37,71508460,200302274⟩ := move_good p976 54

set_option maxRecDepth 30000 in
private theorem p1009 : Good weight ⟨54,38,78156231,203543092⟩ := move_good p977 54

set_option maxRecDepth 30000 in
private theorem p1010 : Good weight ⟨54,39,86208570,206484391⟩ := move_good p978 54

set_option maxRecDepth 30000 in
private theorem p1011 : Good weight ⟨54,40,93685418,209015946⟩ := move_good p979 54

set_option maxRecDepth 30000 in
private theorem p1012 : Good weight ⟨54,41,102625591,211182136⟩ := move_good p980 54

set_option maxRecDepth 30000 in
private theorem p1013 : Good weight ⟨54,42,114470395,213235821⟩ := move_good p981 54

set_option maxRecDepth 30000 in
private theorem p1014 : Good weight ⟨54,11,1796974,101673064⟩ := FourthSuffixBank.Cert.stage54 (11,1796974,101673064) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p1015 : Good weight ⟨54,43,114915152,214791242⟩ := by
  have eq : flip weight ⟨54,11,1796974,101673064⟩ = ⟨54,43,114915152,214791242⟩ := by decide +kernel
  exact eq ▸ flip_good p1014

set_option maxRecDepth 30000 in
private theorem p1016 : Good weight ⟨54,11,1796974,101673064⟩ := join_good p951 p1014

set_option maxRecDepth 30000 in
private theorem p1017 : Good weight ⟨54,12,3352395,114870612⟩ := join_good p952 p982

set_option maxRecDepth 30000 in
private theorem p1018 : Good weight ⟨54,13,5406080,123934964⟩ := join_good p953 p983

set_option maxRecDepth 30000 in
private theorem p1019 : Good weight ⟨54,14,7572270,135779768⟩ := join_good p954 p984

set_option maxRecDepth 30000 in
private theorem p1020 : Good weight ⟨54,15,10103825,144719941⟩ := join_good p955 p985

set_option maxRecDepth 30000 in
private theorem p1021 : Good weight ⟨54,16,13045124,152196789⟩ := join_good p956 p986

set_option maxRecDepth 30000 in
private theorem p1022 : Good weight ⟨54,17,16285942,160249128⟩ := join_good p957 p987

set_option maxRecDepth 30000 in
private theorem p1023 : Good weight ⟨54,18,20018213,166896899⟩ := join_good p958 p988

set_option maxRecDepth 30000 in
private theorem p1024 : Good weight ⟨54,19,24295820,172297758⟩ := join_good p959 p989

set_option maxRecDepth 30000 in
private theorem p1025 : Good weight ⟨54,20,28767833,178730598⟩ := join_good p960 p990

set_option maxRecDepth 30000 in
private theorem p1026 : Good weight ⟨54,21,7752688,183807328⟩ := join_good p961 p991

set_option maxRecDepth 30000 in
private theorem p1027 : Good weight ⟨54,22,9918878,187841254⟩ := join_good p962 p992

set_option maxRecDepth 30000 in
private theorem p1028 : Good weight ⟨54,23,12450433,167871734⟩ := join_good p963 p993

set_option maxRecDepth 30000 in
private theorem p1029 : Good weight ⟨54,24,15391732,174147311⟩ := join_good p964 p994

set_option maxRecDepth 30000 in
private theorem p1030 : Good weight ⟨54,25,18632550,179928511⟩ := join_good p965 p995

set_option maxRecDepth 30000 in
private theorem p1031 : Good weight ⟨54,26,22364821,185473775⟩ := join_good p966 p996

set_option maxRecDepth 30000 in
private theorem p1032 : Good weight ⟨54,27,26642428,189945788⟩ := join_good p967 p997

set_option maxRecDepth 30000 in
private theorem p1033 : Good weight ⟨54,28,31114441,194223395⟩ := join_good p968 p998

set_option maxRecDepth 30000 in
private theorem p1034 : Good weight ⟨54,29,36659705,197955666⟩ := join_good p969 p999

set_option maxRecDepth 30000 in
private theorem p1035 : Good weight ⟨54,30,42440905,201196484⟩ := join_good p970 p1000

set_option maxRecDepth 30000 in
private theorem p1036 : Good weight ⟨54,31,48716482,204137783⟩ := join_good p971 p1001

set_option maxRecDepth 30000 in
private theorem p1037 : Good weight ⟨54,32,28746962,206669338⟩ := join_good p972 p1002

set_option maxRecDepth 30000 in
private theorem p1038 : Good weight ⟨54,33,32780888,208835528⟩ := join_good p973 p1003

set_option maxRecDepth 30000 in
private theorem p1039 : Good weight ⟨54,34,37857618,187820383⟩ := join_good p974 p1004

set_option maxRecDepth 30000 in
private theorem p1040 : Good weight ⟨54,35,44290458,192292396⟩ := join_good p975 p1005

set_option maxRecDepth 30000 in
private theorem p1041 : Good weight ⟨54,36,49691317,196570003⟩ := join_good p976 p1007

set_option maxRecDepth 30000 in
private theorem p1042 : Good weight ⟨54,37,56339088,200302274⟩ := join_good p977 p1008

set_option maxRecDepth 30000 in
private theorem p1043 : Good weight ⟨54,38,64391427,203543092⟩ := join_good p978 p1009

set_option maxRecDepth 30000 in
private theorem p1044 : Good weight ⟨54,39,71868275,206484391⟩ := join_good p979 p1010

set_option maxRecDepth 30000 in
private theorem p1045 : Good weight ⟨54,40,80808448,209015946⟩ := join_good p980 p1011

set_option maxRecDepth 30000 in
private theorem p1046 : Good weight ⟨54,41,92653252,211182136⟩ := join_good p981 p1012

set_option maxRecDepth 30000 in
private theorem p1047 : Good weight ⟨54,42,101717604,213235821⟩ := join_good p950 p1013

set_option maxRecDepth 30000 in
private theorem p1048 : Good weight ⟨55,12,24270226,124146316⟩ := move_good p1016 55

set_option maxRecDepth 30000 in
private theorem p1049 : Good weight ⟨55,13,25825647,137343864⟩ := move_good p1017 55

set_option maxRecDepth 30000 in
private theorem p1050 : Good weight ⟨55,14,27879332,146408216⟩ := move_good p1018 55

set_option maxRecDepth 30000 in
private theorem p1051 : Good weight ⟨55,15,30045522,158253020⟩ := move_good p1019 55

set_option maxRecDepth 30000 in
private theorem p1052 : Good weight ⟨55,16,32577077,167193193⟩ := move_good p1020 55

set_option maxRecDepth 30000 in
private theorem p1053 : Good weight ⟨55,17,35518376,174670041⟩ := move_good p1021 55

set_option maxRecDepth 30000 in
private theorem p1054 : Good weight ⟨55,18,38759194,182722380⟩ := move_good p1022 55

set_option maxRecDepth 30000 in
private theorem p1055 : Good weight ⟨55,19,42491465,189370151⟩ := move_good p1023 55

set_option maxRecDepth 30000 in
private theorem p1056 : Good weight ⟨55,20,46769072,194771010⟩ := move_good p1024 55

set_option maxRecDepth 30000 in
private theorem p1057 : Good weight ⟨55,21,51241085,201203850⟩ := move_good p1025 55

set_option maxRecDepth 30000 in
private theorem p1058 : Good weight ⟨55,22,30225940,206280580⟩ := move_good p1026 55

set_option maxRecDepth 30000 in
private theorem p1059 : Good weight ⟨55,23,32392130,210314506⟩ := move_good p1027 55

set_option maxRecDepth 30000 in
private theorem p1060 : Good weight ⟨55,24,34923685,190344986⟩ := move_good p1028 55

set_option maxRecDepth 30000 in
private theorem p1061 : Good weight ⟨55,25,37864984,196620563⟩ := move_good p1029 55

set_option maxRecDepth 30000 in
private theorem p1062 : Good weight ⟨55,26,41105802,202401763⟩ := move_good p1030 55

set_option maxRecDepth 30000 in
private theorem p1063 : Good weight ⟨55,27,44838073,207947027⟩ := move_good p1031 55

set_option maxRecDepth 30000 in
private theorem p1064 : Good weight ⟨55,28,49115680,212419040⟩ := move_good p1032 55

set_option maxRecDepth 30000 in
private theorem p1065 : Good weight ⟨55,29,53587693,216696647⟩ := move_good p1033 55

set_option maxRecDepth 30000 in
private theorem p1066 : Good weight ⟨55,30,59132957,220428918⟩ := move_good p1034 55

set_option maxRecDepth 30000 in
private theorem p1067 : Good weight ⟨55,31,64914157,223669736⟩ := move_good p1035 55

set_option maxRecDepth 30000 in
private theorem p1068 : Good weight ⟨55,32,71189734,226611035⟩ := move_good p1036 55

set_option maxRecDepth 30000 in
private theorem p1069 : Good weight ⟨55,33,51220214,229142590⟩ := move_good p1037 55

set_option maxRecDepth 30000 in
private theorem p1070 : Good weight ⟨55,34,55254140,231308780⟩ := move_good p1038 55

set_option maxRecDepth 30000 in
private theorem p1071 : Good weight ⟨55,35,60330870,210293635⟩ := move_good p1039 55

set_option maxRecDepth 30000 in
private theorem p1072 : Good weight ⟨55,36,66763710,214765648⟩ := move_good p1040 55

set_option maxRecDepth 30000 in
private theorem p1073 : Good weight ⟨55,36,232860611,234917886⟩ := move_good p1006 55

set_option maxRecDepth 30000 in
private theorem p1074 : Good weight ⟨55,37,72164569,219043255⟩ := move_good p1041 55

set_option maxRecDepth 30000 in
private theorem p1075 : Good weight ⟨55,38,78812340,222775526⟩ := move_good p1042 55

set_option maxRecDepth 30000 in
private theorem p1076 : Good weight ⟨55,39,86864679,226016344⟩ := move_good p1043 55

set_option maxRecDepth 30000 in
private theorem p1077 : Good weight ⟨55,40,94341527,228957643⟩ := move_good p1044 55

set_option maxRecDepth 30000 in
private theorem p1078 : Good weight ⟨55,41,103281700,231489198⟩ := move_good p1045 55

set_option maxRecDepth 30000 in
private theorem p1079 : Good weight ⟨55,42,115126504,233655388⟩ := move_good p1046 55

set_option maxRecDepth 30000 in
private theorem p1080 : Good weight ⟨55,43,124190856,235709073⟩ := move_good p1047 55

set_option maxRecDepth 30000 in
private theorem p1081 : Good weight ⟨55,11,1796974,111416070⟩ := FourthSuffixBank.Cert.stage55 (11,1796974,111416070) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p1082 : Good weight ⟨55,44,127645398,237264494⟩ := by
  have eq : flip weight ⟨55,11,1796974,111416070⟩ = ⟨55,44,127645398,237264494⟩ := by decide +kernel
  exact eq ▸ flip_good p1081

set_option maxRecDepth 30000 in
private theorem p1083 : Good weight ⟨55,11,1796974,111416070⟩ := join_good p1016 p1081

set_option maxRecDepth 30000 in
private theorem p1084 : Good weight ⟨55,12,3352395,124146316⟩ := join_good p1017 p1048

set_option maxRecDepth 30000 in
private theorem p1085 : Good weight ⟨55,13,5406080,137343864⟩ := join_good p1018 p1049

set_option maxRecDepth 30000 in
private theorem p1086 : Good weight ⟨55,14,7572270,146408216⟩ := join_good p1019 p1050

set_option maxRecDepth 30000 in
private theorem p1087 : Good weight ⟨55,15,10103825,158253020⟩ := join_good p1020 p1051

set_option maxRecDepth 30000 in
private theorem p1088 : Good weight ⟨55,16,13045124,167193193⟩ := join_good p1021 p1052

set_option maxRecDepth 30000 in
private theorem p1089 : Good weight ⟨55,17,16285942,174670041⟩ := join_good p1022 p1053

set_option maxRecDepth 30000 in
private theorem p1090 : Good weight ⟨55,18,20018213,182722380⟩ := join_good p1023 p1054

set_option maxRecDepth 30000 in
private theorem p1091 : Good weight ⟨55,19,24295820,189370151⟩ := join_good p1024 p1055

set_option maxRecDepth 30000 in
private theorem p1092 : Good weight ⟨55,20,28767833,194771010⟩ := join_good p1025 p1056

set_option maxRecDepth 30000 in
private theorem p1093 : Good weight ⟨55,21,7752688,201203850⟩ := join_good p1026 p1057

set_option maxRecDepth 30000 in
private theorem p1094 : Good weight ⟨55,22,9918878,206280580⟩ := join_good p1027 p1058

set_option maxRecDepth 30000 in
private theorem p1095 : Good weight ⟨55,23,12450433,210314506⟩ := join_good p1028 p1059

set_option maxRecDepth 30000 in
private theorem p1096 : Good weight ⟨55,24,15391732,190344986⟩ := join_good p1029 p1060

set_option maxRecDepth 30000 in
private theorem p1097 : Good weight ⟨55,25,18632550,196620563⟩ := join_good p1030 p1061

set_option maxRecDepth 30000 in
private theorem p1098 : Good weight ⟨55,26,22364821,202401763⟩ := join_good p1031 p1062

set_option maxRecDepth 30000 in
private theorem p1099 : Good weight ⟨55,27,26642428,207947027⟩ := join_good p1032 p1063

set_option maxRecDepth 30000 in
private theorem p1100 : Good weight ⟨55,28,31114441,212419040⟩ := join_good p1033 p1064

set_option maxRecDepth 30000 in
private theorem p1101 : Good weight ⟨55,29,36659705,216696647⟩ := join_good p1034 p1065

set_option maxRecDepth 30000 in
private theorem p1102 : Good weight ⟨55,30,42440905,220428918⟩ := join_good p1035 p1066

set_option maxRecDepth 30000 in
private theorem p1103 : Good weight ⟨55,31,48716482,223669736⟩ := join_good p1036 p1067

set_option maxRecDepth 30000 in
private theorem p1104 : Good weight ⟨55,32,28746962,226611035⟩ := join_good p1037 p1068

set_option maxRecDepth 30000 in
private theorem p1105 : Good weight ⟨55,33,32780888,229142590⟩ := join_good p1038 p1069

set_option maxRecDepth 30000 in
private theorem p1106 : Good weight ⟨55,34,37857618,231308780⟩ := join_good p1039 p1070

set_option maxRecDepth 30000 in
private theorem p1107 : Good weight ⟨55,35,44290458,210293635⟩ := join_good p1040 p1071

set_option maxRecDepth 30000 in
private theorem p1108 : Good weight ⟨55,36,49691317,214765648⟩ := join_good p1041 p1072

set_option maxRecDepth 30000 in
private theorem p1109 : Good weight ⟨55,37,56339088,219043255⟩ := join_good p1042 p1074

set_option maxRecDepth 30000 in
private theorem p1110 : Good weight ⟨55,38,64391427,222775526⟩ := join_good p1043 p1075

set_option maxRecDepth 30000 in
private theorem p1111 : Good weight ⟨55,39,71868275,226016344⟩ := join_good p1044 p1076

set_option maxRecDepth 30000 in
private theorem p1112 : Good weight ⟨55,40,80808448,228957643⟩ := join_good p1045 p1077

set_option maxRecDepth 30000 in
private theorem p1113 : Good weight ⟨55,41,92653252,231489198⟩ := join_good p1046 p1078

set_option maxRecDepth 30000 in
private theorem p1114 : Good weight ⟨55,42,101717604,233655388⟩ := join_good p1047 p1079

set_option maxRecDepth 30000 in
private theorem p1115 : Good weight ⟨55,43,114915152,235709073⟩ := join_good p1015 p1080

set_option maxRecDepth 30000 in
private theorem p1116 : Good weight ⟨56,12,26327555,135946651⟩ := move_good p1083 56

set_option maxRecDepth 30000 in
private theorem p1117 : Good weight ⟨56,13,27882976,148676897⟩ := move_good p1084 56

set_option maxRecDepth 30000 in
private theorem p1118 : Good weight ⟨56,14,29936661,161874445⟩ := move_good p1085 56

set_option maxRecDepth 30000 in
private theorem p1119 : Good weight ⟨56,15,32102851,170938797⟩ := move_good p1086 56

set_option maxRecDepth 30000 in
private theorem p1120 : Good weight ⟨56,16,34634406,182783601⟩ := move_good p1087 56

set_option maxRecDepth 30000 in
private theorem p1121 : Good weight ⟨56,17,37575705,191723774⟩ := move_good p1088 56

set_option maxRecDepth 30000 in
private theorem p1122 : Good weight ⟨56,18,40816523,199200622⟩ := move_good p1089 56

set_option maxRecDepth 30000 in
private theorem p1123 : Good weight ⟨56,19,44548794,207252961⟩ := move_good p1090 56

set_option maxRecDepth 30000 in
private theorem p1124 : Good weight ⟨56,20,48826401,213900732⟩ := move_good p1091 56

set_option maxRecDepth 30000 in
private theorem p1125 : Good weight ⟨56,20,28674163,30731438⟩ := move_good p1 56

set_option maxRecDepth 30000 in
private theorem p1126 : Good weight ⟨56,21,53298414,219301591⟩ := move_good p1092 56

set_option maxRecDepth 30000 in
private theorem p1127 : Good weight ⟨56,22,32283269,225734431⟩ := move_good p1093 56

set_option maxRecDepth 30000 in
private theorem p1128 : Good weight ⟨56,23,34449459,230811161⟩ := move_good p1094 56

set_option maxRecDepth 30000 in
private theorem p1129 : Good weight ⟨56,24,36981014,234845087⟩ := move_good p1095 56

set_option maxRecDepth 30000 in
private theorem p1130 : Good weight ⟨56,25,39922313,214875567⟩ := move_good p1096 56

set_option maxRecDepth 30000 in
private theorem p1131 : Good weight ⟨56,26,43163131,221151144⟩ := move_good p1097 56

set_option maxRecDepth 30000 in
private theorem p1132 : Good weight ⟨56,27,46895402,226932344⟩ := move_good p1098 56

set_option maxRecDepth 30000 in
private theorem p1133 : Good weight ⟨56,28,51173009,232477608⟩ := move_good p1099 56

set_option maxRecDepth 30000 in
private theorem p1134 : Good weight ⟨56,29,55645022,236949621⟩ := move_good p1100 56

set_option maxRecDepth 30000 in
private theorem p1135 : Good weight ⟨56,30,61190286,241227228⟩ := move_good p1101 56

set_option maxRecDepth 30000 in
private theorem p1136 : Good weight ⟨56,31,66971486,244959499⟩ := move_good p1102 56

set_option maxRecDepth 30000 in
private theorem p1137 : Good weight ⟨56,32,73247063,248200317⟩ := move_good p1103 56

set_option maxRecDepth 30000 in
private theorem p1138 : Good weight ⟨56,33,53277543,251141616⟩ := move_good p1104 56

set_option maxRecDepth 30000 in
private theorem p1139 : Good weight ⟨56,34,57311469,253673171⟩ := move_good p1105 56

set_option maxRecDepth 30000 in
private theorem p1140 : Good weight ⟨56,35,62388199,255839361⟩ := move_good p1106 56

set_option maxRecDepth 30000 in
private theorem p1141 : Good weight ⟨56,36,68821039,234824216⟩ := move_good p1107 56

set_option maxRecDepth 30000 in
private theorem p1142 : Good weight ⟨56,37,74221898,239296229⟩ := move_good p1108 56

set_option maxRecDepth 30000 in
private theorem p1143 : Good weight ⟨56,38,80869669,243573836⟩ := move_good p1109 56

set_option maxRecDepth 30000 in
private theorem p1144 : Good weight ⟨56,39,88922008,247306107⟩ := move_good p1110 56

set_option maxRecDepth 30000 in
private theorem p1145 : Good weight ⟨56,40,96398856,250546925⟩ := move_good p1111 56

set_option maxRecDepth 30000 in
private theorem p1146 : Good weight ⟨56,41,105339029,253488224⟩ := move_good p1112 56

set_option maxRecDepth 30000 in
private theorem p1147 : Good weight ⟨56,42,117183833,256019779⟩ := move_good p1113 56

set_option maxRecDepth 30000 in
private theorem p1148 : Good weight ⟨56,43,126248185,258185969⟩ := move_good p1114 56

set_option maxRecDepth 30000 in
private theorem p1149 : Good weight ⟨56,44,139445733,260239654⟩ := move_good p1115 56

set_option maxRecDepth 30000 in
private theorem p1150 : Good weight ⟨56,11,1796974,120291651⟩ := FourthSuffixBank.Cert.stage56 (11,1796974,120291651) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p1151 : Good weight ⟨56,45,143300398,261795075⟩ := by
  have eq : flip weight ⟨56,11,1796974,120291651⟩ = ⟨56,45,143300398,261795075⟩ := by decide +kernel
  exact eq ▸ flip_good p1150

set_option maxRecDepth 30000 in
private theorem p1152 : Good weight ⟨56,11,1796974,120291651⟩ := join_good p1083 p1150

set_option maxRecDepth 30000 in
private theorem p1153 : Good weight ⟨56,12,3352395,135946651⟩ := join_good p1084 p1116

set_option maxRecDepth 30000 in
private theorem p1154 : Good weight ⟨56,13,5406080,148676897⟩ := join_good p1085 p1117

set_option maxRecDepth 30000 in
private theorem p1155 : Good weight ⟨56,14,7572270,161874445⟩ := join_good p1086 p1118

set_option maxRecDepth 30000 in
private theorem p1156 : Good weight ⟨56,15,10103825,170938797⟩ := join_good p1087 p1119

set_option maxRecDepth 30000 in
private theorem p1157 : Good weight ⟨56,16,13045124,182783601⟩ := join_good p1088 p1120

set_option maxRecDepth 30000 in
private theorem p1158 : Good weight ⟨56,17,16285942,191723774⟩ := join_good p1089 p1121

set_option maxRecDepth 30000 in
private theorem p1159 : Good weight ⟨56,18,20018213,199200622⟩ := join_good p1090 p1122

set_option maxRecDepth 30000 in
private theorem p1160 : Good weight ⟨56,19,24295820,207252961⟩ := join_good p1091 p1123

set_option maxRecDepth 30000 in
private theorem p1161 : Good weight ⟨56,20,28674163,194771010⟩ := join_good p1125 p1092

set_option maxRecDepth 30000 in
private theorem p1162 : Good weight ⟨56,20,28674163,213900732⟩ := join_good p1161 p1124

set_option maxRecDepth 30000 in
private theorem p1163 : Good weight ⟨56,21,7752688,219301591⟩ := join_good p1093 p1126

set_option maxRecDepth 30000 in
private theorem p1164 : Good weight ⟨56,22,9918878,225734431⟩ := join_good p1094 p1127

set_option maxRecDepth 30000 in
private theorem p1165 : Good weight ⟨56,23,12450433,230811161⟩ := join_good p1095 p1128

set_option maxRecDepth 30000 in
private theorem p1166 : Good weight ⟨56,24,15391732,234845087⟩ := join_good p1096 p1129

set_option maxRecDepth 30000 in
private theorem p1167 : Good weight ⟨56,25,18632550,214875567⟩ := join_good p1097 p1130

set_option maxRecDepth 30000 in
private theorem p1168 : Good weight ⟨56,26,22364821,221151144⟩ := join_good p1098 p1131

set_option maxRecDepth 30000 in
private theorem p1169 : Good weight ⟨56,27,26642428,226932344⟩ := join_good p1099 p1132

set_option maxRecDepth 30000 in
private theorem p1170 : Good weight ⟨56,28,31114441,232477608⟩ := join_good p1100 p1133

set_option maxRecDepth 30000 in
private theorem p1171 : Good weight ⟨56,29,36659705,236949621⟩ := join_good p1101 p1134

set_option maxRecDepth 30000 in
private theorem p1172 : Good weight ⟨56,30,42440905,241227228⟩ := join_good p1102 p1135

set_option maxRecDepth 30000 in
private theorem p1173 : Good weight ⟨56,31,48716482,244959499⟩ := join_good p1103 p1136

set_option maxRecDepth 30000 in
private theorem p1174 : Good weight ⟨56,32,28746962,248200317⟩ := join_good p1104 p1137

set_option maxRecDepth 30000 in
private theorem p1175 : Good weight ⟨56,33,32780888,251141616⟩ := join_good p1105 p1138

set_option maxRecDepth 30000 in
private theorem p1176 : Good weight ⟨56,34,37857618,253673171⟩ := join_good p1106 p1139

set_option maxRecDepth 30000 in
private theorem p1177 : Good weight ⟨56,35,44290458,255839361⟩ := join_good p1107 p1140

set_option maxRecDepth 30000 in
private theorem p1178 : Good weight ⟨56,36,49691317,234824216⟩ := join_good p1108 p1141

set_option maxRecDepth 30000 in
private theorem p1179 : Good weight ⟨56,36,49691317,234917886⟩ := join_good p1178 p1073

set_option maxRecDepth 30000 in
private theorem p1180 : Good weight ⟨56,37,56339088,239296229⟩ := join_good p1109 p1142

set_option maxRecDepth 30000 in
private theorem p1181 : Good weight ⟨56,38,64391427,243573836⟩ := join_good p1110 p1143

set_option maxRecDepth 30000 in
private theorem p1182 : Good weight ⟨56,39,71868275,247306107⟩ := join_good p1111 p1144

set_option maxRecDepth 30000 in
private theorem p1183 : Good weight ⟨56,40,80808448,250546925⟩ := join_good p1112 p1145

set_option maxRecDepth 30000 in
private theorem p1184 : Good weight ⟨56,41,92653252,253488224⟩ := join_good p1113 p1146

set_option maxRecDepth 30000 in
private theorem p1185 : Good weight ⟨56,42,101717604,256019779⟩ := join_good p1114 p1147

set_option maxRecDepth 30000 in
private theorem p1186 : Good weight ⟨56,43,114915152,258185969⟩ := join_good p1115 p1148

set_option maxRecDepth 30000 in
private theorem p1187 : Good weight ⟨56,44,127645398,260239654⟩ := join_good p1082 p1149

set_option maxRecDepth 30000 in
private theorem p1188 : Good weight ⟨57,12,27775472,146270149⟩ := move_good p1152 57

set_option maxRecDepth 30000 in
private theorem p1189 : Good weight ⟨57,13,29330893,161925149⟩ := move_good p1153 57

set_option maxRecDepth 30000 in
private theorem p1190 : Good weight ⟨57,14,31384578,174655395⟩ := move_good p1154 57

set_option maxRecDepth 30000 in
private theorem p1191 : Good weight ⟨57,15,33550768,187852943⟩ := move_good p1155 57

set_option maxRecDepth 30000 in
private theorem p1192 : Good weight ⟨57,16,36082323,196917295⟩ := move_good p1156 57

set_option maxRecDepth 30000 in
private theorem p1193 : Good weight ⟨57,17,39023622,208762099⟩ := move_good p1157 57

set_option maxRecDepth 30000 in
private theorem p1194 : Good weight ⟨57,18,42264440,217702272⟩ := move_good p1158 57

set_option maxRecDepth 30000 in
private theorem p1195 : Good weight ⟨57,19,45996711,225179120⟩ := move_good p1159 57

set_option maxRecDepth 30000 in
private theorem p1196 : Good weight ⟨57,20,50274318,233231459⟩ := move_good p1160 57

set_option maxRecDepth 30000 in
private theorem p1197 : Good weight ⟨57,21,54652661,239879230⟩ := move_good p1162 57

set_option maxRecDepth 30000 in
private theorem p1198 : Good weight ⟨57,22,33731186,245280089⟩ := move_good p1163 57

set_option maxRecDepth 30000 in
private theorem p1199 : Good weight ⟨57,23,35897376,251712929⟩ := move_good p1164 57

set_option maxRecDepth 30000 in
private theorem p1200 : Good weight ⟨57,24,38428931,256789659⟩ := move_good p1165 57

set_option maxRecDepth 30000 in
private theorem p1201 : Good weight ⟨57,25,41370230,260823585⟩ := move_good p1166 57

set_option maxRecDepth 30000 in
private theorem p1202 : Good weight ⟨57,26,44611048,240854065⟩ := move_good p1167 57

set_option maxRecDepth 30000 in
private theorem p1203 : Good weight ⟨57,27,48343319,247129642⟩ := move_good p1168 57

set_option maxRecDepth 30000 in
private theorem p1204 : Good weight ⟨57,28,52620926,252910842⟩ := move_good p1169 57

set_option maxRecDepth 30000 in
private theorem p1205 : Good weight ⟨57,29,57092939,258456106⟩ := move_good p1170 57

set_option maxRecDepth 30000 in
private theorem p1206 : Good weight ⟨57,30,62638203,262928119⟩ := move_good p1171 57

set_option maxRecDepth 30000 in
private theorem p1207 : Good weight ⟨57,31,68419403,267205726⟩ := move_good p1172 57

set_option maxRecDepth 30000 in
private theorem p1208 : Good weight ⟨57,32,74694980,270937997⟩ := move_good p1173 57

set_option maxRecDepth 30000 in
private theorem p1209 : Good weight ⟨57,33,54725460,274178815⟩ := move_good p1174 57

set_option maxRecDepth 30000 in
private theorem p1210 : Good weight ⟨57,34,58759386,277120114⟩ := move_good p1175 57

set_option maxRecDepth 30000 in
private theorem p1211 : Good weight ⟨57,35,63836116,279651669⟩ := move_good p1176 57

set_option maxRecDepth 30000 in
private theorem p1212 : Good weight ⟨57,36,70268956,281817859⟩ := move_good p1177 57

set_option maxRecDepth 30000 in
private theorem p1213 : Good weight ⟨57,37,75669815,260896384⟩ := move_good p1179 57

set_option maxRecDepth 30000 in
private theorem p1214 : Good weight ⟨57,38,82317586,265274727⟩ := move_good p1180 57

set_option maxRecDepth 30000 in
private theorem p1215 : Good weight ⟨57,39,90369925,269552334⟩ := move_good p1181 57

set_option maxRecDepth 30000 in
private theorem p1216 : Good weight ⟨57,40,97846773,273284605⟩ := move_good p1182 57

set_option maxRecDepth 30000 in
private theorem p1217 : Good weight ⟨57,41,106786946,276525423⟩ := move_good p1183 57

set_option maxRecDepth 30000 in
private theorem p1218 : Good weight ⟨57,42,118631750,279466722⟩ := move_good p1184 57

set_option maxRecDepth 30000 in
private theorem p1219 : Good weight ⟨57,43,127696102,281998277⟩ := move_good p1185 57

set_option maxRecDepth 30000 in
private theorem p1220 : Good weight ⟨57,44,140893650,284164467⟩ := move_good p1186 57

set_option maxRecDepth 30000 in
private theorem p1221 : Good weight ⟨57,45,153623896,286218152⟩ := move_good p1187 57

set_option maxRecDepth 30000 in
private theorem p1222 : Good weight ⟨57,11,1796974,132000894⟩ := FourthSuffixBank.Cert.stage57 (11,1796974,132000894) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p1223 : Good weight ⟨57,46,157569653,287773573⟩ := by
  have eq : flip weight ⟨57,11,1796974,132000894⟩ = ⟨57,46,157569653,287773573⟩ := by decide +kernel
  exact eq ▸ flip_good p1222

set_option maxRecDepth 30000 in
private theorem p1224 : Good weight ⟨57,12,3352395,146270149⟩ := join_good p1153 p1188

set_option maxRecDepth 30000 in
private theorem p1225 : Good weight ⟨57,13,5406080,161925149⟩ := join_good p1154 p1189

set_option maxRecDepth 30000 in
private theorem p1226 : Good weight ⟨57,14,7572270,174655395⟩ := join_good p1155 p1190

set_option maxRecDepth 30000 in
private theorem p1227 : Good weight ⟨57,15,10103825,187852943⟩ := join_good p1156 p1191

set_option maxRecDepth 30000 in
private theorem p1228 : Good weight ⟨57,16,13045124,196917295⟩ := join_good p1157 p1192

set_option maxRecDepth 30000 in
private theorem p1229 : Good weight ⟨57,17,16285942,208762099⟩ := join_good p1158 p1193

set_option maxRecDepth 30000 in
private theorem p1230 : Good weight ⟨57,18,20018213,217702272⟩ := join_good p1159 p1194

set_option maxRecDepth 30000 in
private theorem p1231 : Good weight ⟨57,19,24295820,225179120⟩ := join_good p1160 p1195

set_option maxRecDepth 30000 in
private theorem p1232 : Good weight ⟨57,20,28674163,233231459⟩ := join_good p1162 p1196

set_option maxRecDepth 30000 in
private theorem p1233 : Good weight ⟨57,21,7752688,239879230⟩ := join_good p1163 p1197

set_option maxRecDepth 30000 in
private theorem p1234 : Good weight ⟨57,22,9918878,245280089⟩ := join_good p1164 p1198

set_option maxRecDepth 30000 in
private theorem p1235 : Good weight ⟨57,23,12450433,251712929⟩ := join_good p1165 p1199

set_option maxRecDepth 30000 in
private theorem p1236 : Good weight ⟨57,24,15391732,256789659⟩ := join_good p1166 p1200

set_option maxRecDepth 30000 in
private theorem p1237 : Good weight ⟨57,25,18632550,260823585⟩ := join_good p1167 p1201

set_option maxRecDepth 30000 in
private theorem p1238 : Good weight ⟨57,26,22364821,240854065⟩ := join_good p1168 p1202

set_option maxRecDepth 30000 in
private theorem p1239 : Good weight ⟨57,27,26642428,247129642⟩ := join_good p1169 p1203

set_option maxRecDepth 30000 in
private theorem p1240 : Good weight ⟨57,28,31114441,252910842⟩ := join_good p1170 p1204

set_option maxRecDepth 30000 in
private theorem p1241 : Good weight ⟨57,29,36659705,258456106⟩ := join_good p1171 p1205

set_option maxRecDepth 30000 in
private theorem p1242 : Good weight ⟨57,30,42440905,262928119⟩ := join_good p1172 p1206

set_option maxRecDepth 30000 in
private theorem p1243 : Good weight ⟨57,31,48716482,267205726⟩ := join_good p1173 p1207

set_option maxRecDepth 30000 in
private theorem p1244 : Good weight ⟨57,32,28746962,270937997⟩ := join_good p1174 p1208

set_option maxRecDepth 30000 in
private theorem p1245 : Good weight ⟨57,33,32780888,274178815⟩ := join_good p1175 p1209

set_option maxRecDepth 30000 in
private theorem p1246 : Good weight ⟨57,34,37857618,277120114⟩ := join_good p1176 p1210

set_option maxRecDepth 30000 in
private theorem p1247 : Good weight ⟨57,35,44290458,279651669⟩ := join_good p1177 p1211

set_option maxRecDepth 30000 in
private theorem p1248 : Good weight ⟨57,36,49691317,281817859⟩ := join_good p1179 p1212

set_option maxRecDepth 30000 in
private theorem p1249 : Good weight ⟨57,37,56339088,260896384⟩ := join_good p1180 p1213

set_option maxRecDepth 30000 in
private theorem p1250 : Good weight ⟨57,38,64391427,265274727⟩ := join_good p1181 p1214

set_option maxRecDepth 30000 in
private theorem p1251 : Good weight ⟨57,39,71868275,269552334⟩ := join_good p1182 p1215

set_option maxRecDepth 30000 in
private theorem p1252 : Good weight ⟨57,40,80808448,273284605⟩ := join_good p1183 p1216

set_option maxRecDepth 30000 in
private theorem p1253 : Good weight ⟨57,41,92653252,276525423⟩ := join_good p1184 p1217

set_option maxRecDepth 30000 in
private theorem p1254 : Good weight ⟨57,42,101717604,279466722⟩ := join_good p1185 p1218

set_option maxRecDepth 30000 in
private theorem p1255 : Good weight ⟨57,43,114915152,281998277⟩ := join_good p1186 p1219

set_option maxRecDepth 30000 in
private theorem p1256 : Good weight ⟨57,44,127645398,284164467⟩ := join_good p1187 p1220

set_option maxRecDepth 30000 in
private theorem p1257 : Good weight ⟨57,45,143300398,286218152⟩ := join_good p1151 p1221

set_option maxRecDepth 30000 in
private theorem p1258 : Good weight ⟨58,13,30078428,172996182⟩ := move_good p1224 58

set_option maxRecDepth 30000 in
private theorem p1259 : Good weight ⟨58,14,32132113,188651182⟩ := move_good p1225 58

set_option maxRecDepth 30000 in
private theorem p1260 : Good weight ⟨58,15,34298303,201381428⟩ := move_good p1226 58

set_option maxRecDepth 30000 in
private theorem p1261 : Good weight ⟨58,16,36829858,214578976⟩ := move_good p1227 58

set_option maxRecDepth 30000 in
private theorem p1262 : Good weight ⟨58,17,39771157,223643328⟩ := move_good p1228 58

set_option maxRecDepth 30000 in
private theorem p1263 : Good weight ⟨58,18,43011975,235488132⟩ := move_good p1229 58

set_option maxRecDepth 30000 in
private theorem p1264 : Good weight ⟨58,19,46744246,244428305⟩ := move_good p1230 58

set_option maxRecDepth 30000 in
private theorem p1265 : Good weight ⟨58,20,51021853,251905153⟩ := move_good p1231 58

set_option maxRecDepth 30000 in
private theorem p1266 : Good weight ⟨58,21,55400196,259957492⟩ := move_good p1232 58

set_option maxRecDepth 30000 in
private theorem p1267 : Good weight ⟨58,22,34478721,266605263⟩ := move_good p1233 58

set_option maxRecDepth 30000 in
private theorem p1268 : Good weight ⟨58,23,36644911,272006122⟩ := move_good p1234 58

set_option maxRecDepth 30000 in
private theorem p1269 : Good weight ⟨58,24,39176466,278438962⟩ := move_good p1235 58

set_option maxRecDepth 30000 in
private theorem p1270 : Good weight ⟨58,25,42117765,283515692⟩ := move_good p1236 58

set_option maxRecDepth 30000 in
private theorem p1271 : Good weight ⟨58,26,45358583,287549618⟩ := move_good p1237 58

set_option maxRecDepth 30000 in
private theorem p1272 : Good weight ⟨58,27,49090854,267580098⟩ := move_good p1238 58

set_option maxRecDepth 30000 in
private theorem p1273 : Good weight ⟨58,28,53368461,273855675⟩ := move_good p1239 58

set_option maxRecDepth 30000 in
private theorem p1274 : Good weight ⟨58,29,57840474,279636875⟩ := move_good p1240 58

set_option maxRecDepth 30000 in
private theorem p1275 : Good weight ⟨58,30,63385738,285182139⟩ := move_good p1241 58

set_option maxRecDepth 30000 in
private theorem p1276 : Good weight ⟨58,31,69166938,289654152⟩ := move_good p1242 58

set_option maxRecDepth 30000 in
private theorem p1277 : Good weight ⟨58,32,75442515,293931759⟩ := move_good p1243 58

set_option maxRecDepth 30000 in
private theorem p1278 : Good weight ⟨58,33,55472995,297664030⟩ := move_good p1244 58

set_option maxRecDepth 30000 in
private theorem p1279 : Good weight ⟨58,34,59506921,300904848⟩ := move_good p1245 58

set_option maxRecDepth 30000 in
private theorem p1280 : Good weight ⟨58,35,64583651,303846147⟩ := move_good p1246 58

set_option maxRecDepth 30000 in
private theorem p1281 : Good weight ⟨58,36,71016491,306377702⟩ := move_good p1247 58

set_option maxRecDepth 30000 in
private theorem p1282 : Good weight ⟨58,37,76417350,308543892⟩ := move_good p1248 58

set_option maxRecDepth 30000 in
private theorem p1283 : Good weight ⟨58,38,83065121,287622417⟩ := move_good p1249 58

set_option maxRecDepth 30000 in
private theorem p1284 : Good weight ⟨58,39,91117460,292000760⟩ := move_good p1250 58

set_option maxRecDepth 30000 in
private theorem p1285 : Good weight ⟨58,40,98594308,296278367⟩ := move_good p1251 58

set_option maxRecDepth 30000 in
private theorem p1286 : Good weight ⟨58,41,107534481,300010638⟩ := move_good p1252 58

set_option maxRecDepth 30000 in
private theorem p1287 : Good weight ⟨58,42,119379285,303251456⟩ := move_good p1253 58

set_option maxRecDepth 30000 in
private theorem p1288 : Good weight ⟨58,43,128443637,306192755⟩ := move_good p1254 58

set_option maxRecDepth 30000 in
private theorem p1289 : Good weight ⟨58,44,141641185,308724310⟩ := move_good p1255 58

set_option maxRecDepth 30000 in
private theorem p1290 : Good weight ⟨58,45,154371431,310890500⟩ := move_good p1256 58

set_option maxRecDepth 30000 in
private theorem p1291 : Good weight ⟨58,46,170026431,312944185⟩ := move_good p1257 58

set_option maxRecDepth 30000 in
private theorem p1292 : Good weight ⟨58,11,1796974,142523112⟩ := FourthSuffixBank.Cert.stage58 (11,1796974,142523112) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p1293 : Good weight ⟨58,47,173773468,314499606⟩ := by
  have eq : flip weight ⟨58,11,1796974,142523112⟩ = ⟨58,47,173773468,314499606⟩ := by decide +kernel
  exact eq ▸ flip_good p1292

set_option maxRecDepth 30000 in
private theorem p1294 : Good weight ⟨58,13,5406080,172996182⟩ := join_good p1225 p1258

set_option maxRecDepth 30000 in
private theorem p1295 : Good weight ⟨58,14,7572270,188651182⟩ := join_good p1226 p1259

set_option maxRecDepth 30000 in
private theorem p1296 : Good weight ⟨58,15,10103825,201381428⟩ := join_good p1227 p1260

set_option maxRecDepth 30000 in
private theorem p1297 : Good weight ⟨58,16,13045124,214578976⟩ := join_good p1228 p1261

set_option maxRecDepth 30000 in
private theorem p1298 : Good weight ⟨58,17,16285942,223643328⟩ := join_good p1229 p1262

set_option maxRecDepth 30000 in
private theorem p1299 : Good weight ⟨58,18,20018213,235488132⟩ := join_good p1230 p1263

set_option maxRecDepth 30000 in
private theorem p1300 : Good weight ⟨58,19,24295820,244428305⟩ := join_good p1231 p1264

set_option maxRecDepth 30000 in
private theorem p1301 : Good weight ⟨58,20,28674163,251905153⟩ := join_good p1232 p1265

set_option maxRecDepth 30000 in
private theorem p1302 : Good weight ⟨58,21,7752688,259957492⟩ := join_good p1233 p1266

set_option maxRecDepth 30000 in
private theorem p1303 : Good weight ⟨58,22,9918878,266605263⟩ := join_good p1234 p1267

set_option maxRecDepth 30000 in
private theorem p1304 : Good weight ⟨58,23,12450433,272006122⟩ := join_good p1235 p1268

set_option maxRecDepth 30000 in
private theorem p1305 : Good weight ⟨58,24,15391732,278438962⟩ := join_good p1236 p1269

set_option maxRecDepth 30000 in
private theorem p1306 : Good weight ⟨58,25,18632550,283515692⟩ := join_good p1237 p1270

set_option maxRecDepth 30000 in
private theorem p1307 : Good weight ⟨58,26,22364821,287549618⟩ := join_good p1238 p1271

set_option maxRecDepth 30000 in
private theorem p1308 : Good weight ⟨58,27,26642428,267580098⟩ := join_good p1239 p1272

set_option maxRecDepth 30000 in
private theorem p1309 : Good weight ⟨58,28,31114441,273855675⟩ := join_good p1240 p1273

set_option maxRecDepth 30000 in
private theorem p1310 : Good weight ⟨58,29,36659705,279636875⟩ := join_good p1241 p1274

set_option maxRecDepth 30000 in
private theorem p1311 : Good weight ⟨58,30,42440905,285182139⟩ := join_good p1242 p1275

set_option maxRecDepth 30000 in
private theorem p1312 : Good weight ⟨58,31,48716482,289654152⟩ := join_good p1243 p1276

set_option maxRecDepth 30000 in
private theorem p1313 : Good weight ⟨58,32,28746962,293931759⟩ := join_good p1244 p1277

set_option maxRecDepth 30000 in
private theorem p1314 : Good weight ⟨58,33,32780888,297664030⟩ := join_good p1245 p1278

set_option maxRecDepth 30000 in
private theorem p1315 : Good weight ⟨58,34,37857618,300904848⟩ := join_good p1246 p1279

set_option maxRecDepth 30000 in
private theorem p1316 : Good weight ⟨58,35,44290458,303846147⟩ := join_good p1247 p1280

set_option maxRecDepth 30000 in
private theorem p1317 : Good weight ⟨58,36,49691317,306377702⟩ := join_good p1248 p1281

set_option maxRecDepth 30000 in
private theorem p1318 : Good weight ⟨58,37,56339088,308543892⟩ := join_good p1249 p1282

set_option maxRecDepth 30000 in
private theorem p1319 : Good weight ⟨58,38,64391427,287622417⟩ := join_good p1250 p1283

set_option maxRecDepth 30000 in
private theorem p1320 : Good weight ⟨58,39,71868275,292000760⟩ := join_good p1251 p1284

set_option maxRecDepth 30000 in
private theorem p1321 : Good weight ⟨58,40,80808448,296278367⟩ := join_good p1252 p1285

set_option maxRecDepth 30000 in
private theorem p1322 : Good weight ⟨58,41,92653252,300010638⟩ := join_good p1253 p1286

set_option maxRecDepth 30000 in
private theorem p1323 : Good weight ⟨58,42,101717604,303251456⟩ := join_good p1254 p1287

set_option maxRecDepth 30000 in
private theorem p1324 : Good weight ⟨58,43,114915152,306192755⟩ := join_good p1255 p1288

set_option maxRecDepth 30000 in
private theorem p1325 : Good weight ⟨58,44,127645398,308724310⟩ := join_good p1256 p1289

set_option maxRecDepth 30000 in
private theorem p1326 : Good weight ⟨58,45,143300398,310890500⟩ := join_good p1257 p1290

set_option maxRecDepth 30000 in
private theorem p1327 : Good weight ⟨58,46,157569653,312944185⟩ := join_good p1223 p1291

set_option maxRecDepth 30000 in
private theorem p1328 : Good weight ⟨59,14,36114625,203704727⟩ := move_good p1294 59

set_option maxRecDepth 30000 in
private theorem p1329 : Good weight ⟨59,15,38280815,219359727⟩ := move_good p1295 59

set_option maxRecDepth 30000 in
private theorem p1330 : Good weight ⟨59,16,40812370,232089973⟩ := move_good p1296 59

set_option maxRecDepth 30000 in
private theorem p1331 : Good weight ⟨59,17,43753669,245287521⟩ := move_good p1297 59

set_option maxRecDepth 30000 in
private theorem p1332 : Good weight ⟨59,18,46994487,254351873⟩ := move_good p1298 59

set_option maxRecDepth 30000 in
private theorem p1333 : Good weight ⟨59,19,50726758,266196677⟩ := move_good p1299 59

set_option maxRecDepth 30000 in
private theorem p1334 : Good weight ⟨59,20,55004365,275136850⟩ := move_good p1300 59

set_option maxRecDepth 30000 in
private theorem p1335 : Good weight ⟨59,21,59382708,282613698⟩ := move_good p1301 59

set_option maxRecDepth 30000 in
private theorem p1336 : Good weight ⟨59,22,38461233,290666037⟩ := move_good p1302 59

set_option maxRecDepth 30000 in
private theorem p1337 : Good weight ⟨59,23,40627423,297313808⟩ := move_good p1303 59

set_option maxRecDepth 30000 in
private theorem p1338 : Good weight ⟨59,24,43158978,302714667⟩ := move_good p1304 59

set_option maxRecDepth 30000 in
private theorem p1339 : Good weight ⟨59,25,46100277,309147507⟩ := move_good p1305 59

set_option maxRecDepth 30000 in
private theorem p1340 : Good weight ⟨59,26,49341095,314224237⟩ := move_good p1306 59

set_option maxRecDepth 30000 in
private theorem p1341 : Good weight ⟨59,27,53073366,318258163⟩ := move_good p1307 59

set_option maxRecDepth 30000 in
private theorem p1342 : Good weight ⟨59,28,57350973,298288643⟩ := move_good p1308 59

set_option maxRecDepth 30000 in
private theorem p1343 : Good weight ⟨59,29,61822986,304564220⟩ := move_good p1309 59

set_option maxRecDepth 30000 in
private theorem p1344 : Good weight ⟨59,30,67368250,310345420⟩ := move_good p1310 59

set_option maxRecDepth 30000 in
private theorem p1345 : Good weight ⟨59,31,73149450,315890684⟩ := move_good p1311 59

set_option maxRecDepth 30000 in
private theorem p1346 : Good weight ⟨59,32,79425027,320362697⟩ := move_good p1312 59

set_option maxRecDepth 30000 in
private theorem p1347 : Good weight ⟨59,33,59455507,324640304⟩ := move_good p1313 59

set_option maxRecDepth 30000 in
private theorem p1348 : Good weight ⟨59,34,63489433,328372575⟩ := move_good p1314 59

set_option maxRecDepth 30000 in
private theorem p1349 : Good weight ⟨59,35,68566163,331613393⟩ := move_good p1315 59

set_option maxRecDepth 30000 in
private theorem p1350 : Good weight ⟨59,36,74999003,334554692⟩ := move_good p1316 59

set_option maxRecDepth 30000 in
private theorem p1351 : Good weight ⟨59,37,80399862,337086247⟩ := move_good p1317 59

set_option maxRecDepth 30000 in
private theorem p1352 : Good weight ⟨59,38,87047633,339252437⟩ := move_good p1318 59

set_option maxRecDepth 30000 in
private theorem p1353 : Good weight ⟨59,39,95099972,318330962⟩ := move_good p1319 59

set_option maxRecDepth 30000 in
private theorem p1354 : Good weight ⟨59,40,102576820,322709305⟩ := move_good p1320 59

set_option maxRecDepth 30000 in
private theorem p1355 : Good weight ⟨59,41,111516993,326986912⟩ := move_good p1321 59

set_option maxRecDepth 30000 in
private theorem p1356 : Good weight ⟨59,42,123361797,330719183⟩ := move_good p1322 59

set_option maxRecDepth 30000 in
private theorem p1357 : Good weight ⟨59,43,132426149,333960001⟩ := move_good p1323 59

set_option maxRecDepth 30000 in
private theorem p1358 : Good weight ⟨59,44,145623697,336901300⟩ := move_good p1324 59

set_option maxRecDepth 30000 in
private theorem p1359 : Good weight ⟨59,45,158353943,339432855⟩ := move_good p1325 59

set_option maxRecDepth 30000 in
private theorem p1360 : Good weight ⟨59,46,174008943,341599045⟩ := move_good p1326 59

set_option maxRecDepth 30000 in
private theorem p1361 : Good weight ⟨59,47,188278198,343652730⟩ := move_good p1327 59

set_option maxRecDepth 30000 in
private theorem p1362 : Good weight ⟨59,11,1796974,153957533⟩ := FourthSuffixBank.Cert.stage59 (11,1796974,153957533) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p1363 : Good weight ⟨59,48,193047592,345208151⟩ := by
  have eq : flip weight ⟨59,11,1796974,153957533⟩ = ⟨59,48,193047592,345208151⟩ := by decide +kernel
  exact eq ▸ flip_good p1362

set_option maxRecDepth 30000 in
private theorem p1364 : Good weight ⟨59,14,7572270,203704727⟩ := join_good p1295 p1328

set_option maxRecDepth 30000 in
private theorem p1365 : Good weight ⟨59,15,10103825,219359727⟩ := join_good p1296 p1329

set_option maxRecDepth 30000 in
private theorem p1366 : Good weight ⟨59,16,13045124,232089973⟩ := join_good p1297 p1330

set_option maxRecDepth 30000 in
private theorem p1367 : Good weight ⟨59,17,16285942,245287521⟩ := join_good p1298 p1331

set_option maxRecDepth 30000 in
private theorem p1368 : Good weight ⟨59,18,20018213,254351873⟩ := join_good p1299 p1332

set_option maxRecDepth 30000 in
private theorem p1369 : Good weight ⟨59,19,24295820,266196677⟩ := join_good p1300 p1333

set_option maxRecDepth 30000 in
private theorem p1370 : Good weight ⟨59,20,28674163,275136850⟩ := join_good p1301 p1334

set_option maxRecDepth 30000 in
private theorem p1371 : Good weight ⟨59,21,7752688,282613698⟩ := join_good p1302 p1335

set_option maxRecDepth 30000 in
private theorem p1372 : Good weight ⟨59,22,9918878,290666037⟩ := join_good p1303 p1336

set_option maxRecDepth 30000 in
private theorem p1373 : Good weight ⟨59,23,12450433,297313808⟩ := join_good p1304 p1337

set_option maxRecDepth 30000 in
private theorem p1374 : Good weight ⟨59,24,15391732,302714667⟩ := join_good p1305 p1338

set_option maxRecDepth 30000 in
private theorem p1375 : Good weight ⟨59,25,18632550,309147507⟩ := join_good p1306 p1339

set_option maxRecDepth 30000 in
private theorem p1376 : Good weight ⟨59,26,22364821,314224237⟩ := join_good p1307 p1340

set_option maxRecDepth 30000 in
private theorem p1377 : Good weight ⟨59,27,26642428,318258163⟩ := join_good p1308 p1341

set_option maxRecDepth 30000 in
private theorem p1378 : Good weight ⟨59,28,31114441,298288643⟩ := join_good p1309 p1342

set_option maxRecDepth 30000 in
private theorem p1379 : Good weight ⟨59,29,36659705,304564220⟩ := join_good p1310 p1343

set_option maxRecDepth 30000 in
private theorem p1380 : Good weight ⟨59,30,42440905,310345420⟩ := join_good p1311 p1344

set_option maxRecDepth 30000 in
private theorem p1381 : Good weight ⟨59,31,48716482,315890684⟩ := join_good p1312 p1345

set_option maxRecDepth 30000 in
private theorem p1382 : Good weight ⟨59,32,28746962,320362697⟩ := join_good p1313 p1346

set_option maxRecDepth 30000 in
private theorem p1383 : Good weight ⟨59,33,32780888,324640304⟩ := join_good p1314 p1347

set_option maxRecDepth 30000 in
private theorem p1384 : Good weight ⟨59,34,37857618,328372575⟩ := join_good p1315 p1348

set_option maxRecDepth 30000 in
private theorem p1385 : Good weight ⟨59,35,44290458,331613393⟩ := join_good p1316 p1349

set_option maxRecDepth 30000 in
private theorem p1386 : Good weight ⟨59,36,49691317,334554692⟩ := join_good p1317 p1350

set_option maxRecDepth 30000 in
private theorem p1387 : Good weight ⟨59,37,56339088,337086247⟩ := join_good p1318 p1351

set_option maxRecDepth 30000 in
private theorem p1388 : Good weight ⟨59,38,64391427,339252437⟩ := join_good p1319 p1352

set_option maxRecDepth 30000 in
private theorem p1389 : Good weight ⟨59,39,71868275,318330962⟩ := join_good p1320 p1353

set_option maxRecDepth 30000 in
private theorem p1390 : Good weight ⟨59,40,80808448,322709305⟩ := join_good p1321 p1354

set_option maxRecDepth 30000 in
private theorem p1391 : Good weight ⟨59,41,92653252,326986912⟩ := join_good p1322 p1355

set_option maxRecDepth 30000 in
private theorem p1392 : Good weight ⟨59,42,101717604,330719183⟩ := join_good p1323 p1356

set_option maxRecDepth 30000 in
private theorem p1393 : Good weight ⟨59,43,114915152,333960001⟩ := join_good p1324 p1357

set_option maxRecDepth 30000 in
private theorem p1394 : Good weight ⟨59,44,127645398,336901300⟩ := join_good p1325 p1358

set_option maxRecDepth 30000 in
private theorem p1395 : Good weight ⟨59,45,143300398,339432855⟩ := join_good p1326 p1359

set_option maxRecDepth 30000 in
private theorem p1396 : Good weight ⟨59,46,157569653,341599045⟩ := join_good p1327 p1360

set_option maxRecDepth 30000 in
private theorem p1397 : Good weight ⟨59,47,173773468,343652730⟩ := join_good p1293 p1361

set_option maxRecDepth 30000 in
private theorem p1398 : Good weight ⟨60,15,44584245,240716702⟩ := move_good p1364 60

set_option maxRecDepth 30000 in
private theorem p1399 : Good weight ⟨60,16,47115800,256371702⟩ := move_good p1365 60

set_option maxRecDepth 30000 in
private theorem p1400 : Good weight ⟨60,17,50057099,269101948⟩ := move_good p1366 60

set_option maxRecDepth 30000 in
private theorem p1401 : Good weight ⟨60,18,53297917,282299496⟩ := move_good p1367 60

set_option maxRecDepth 30000 in
private theorem p1402 : Good weight ⟨60,19,57030188,291363848⟩ := move_good p1368 60

set_option maxRecDepth 30000 in
private theorem p1403 : Good weight ⟨60,20,61307795,303208652⟩ := move_good p1369 60

set_option maxRecDepth 30000 in
private theorem p1404 : Good weight ⟨60,21,65686138,312148825⟩ := move_good p1370 60

set_option maxRecDepth 30000 in
private theorem p1405 : Good weight ⟨60,22,44764663,319625673⟩ := move_good p1371 60

set_option maxRecDepth 30000 in
private theorem p1406 : Good weight ⟨60,23,46930853,327678012⟩ := move_good p1372 60

set_option maxRecDepth 30000 in
private theorem p1407 : Good weight ⟨60,24,49462408,334325783⟩ := move_good p1373 60

set_option maxRecDepth 30000 in
private theorem p1408 : Good weight ⟨60,25,52403707,339726642⟩ := move_good p1374 60

set_option maxRecDepth 30000 in
private theorem p1409 : Good weight ⟨60,26,55644525,346159482⟩ := move_good p1375 60

set_option maxRecDepth 30000 in
private theorem p1410 : Good weight ⟨60,27,59376796,351236212⟩ := move_good p1376 60

set_option maxRecDepth 30000 in
private theorem p1411 : Good weight ⟨60,28,63654403,355270138⟩ := move_good p1377 60

set_option maxRecDepth 30000 in
private theorem p1412 : Good weight ⟨60,29,68126416,335300618⟩ := move_good p1378 60

set_option maxRecDepth 30000 in
private theorem p1413 : Good weight ⟨60,30,73671680,341576195⟩ := move_good p1379 60

set_option maxRecDepth 30000 in
private theorem p1414 : Good weight ⟨60,31,79452880,347357395⟩ := move_good p1380 60

set_option maxRecDepth 30000 in
private theorem p1415 : Good weight ⟨60,32,85728457,352902659⟩ := move_good p1381 60

set_option maxRecDepth 30000 in
private theorem p1416 : Good weight ⟨60,33,65758937,357374672⟩ := move_good p1382 60

set_option maxRecDepth 30000 in
private theorem p1417 : Good weight ⟨60,34,69792863,361652279⟩ := move_good p1383 60

set_option maxRecDepth 30000 in
private theorem p1418 : Good weight ⟨60,35,74869593,365384550⟩ := move_good p1384 60

set_option maxRecDepth 30000 in
private theorem p1419 : Good weight ⟨60,36,81302433,368625368⟩ := move_good p1385 60

set_option maxRecDepth 30000 in
private theorem p1420 : Good weight ⟨60,37,86703292,371566667⟩ := move_good p1386 60

set_option maxRecDepth 30000 in
private theorem p1421 : Good weight ⟨60,38,93351063,374098222⟩ := move_good p1387 60

set_option maxRecDepth 30000 in
private theorem p1422 : Good weight ⟨60,39,101403402,376264412⟩ := move_good p1388 60

set_option maxRecDepth 30000 in
private theorem p1423 : Good weight ⟨60,40,108880250,355342937⟩ := move_good p1389 60

set_option maxRecDepth 30000 in
private theorem p1424 : Good weight ⟨60,41,117820423,359721280⟩ := move_good p1390 60

set_option maxRecDepth 30000 in
private theorem p1425 : Good weight ⟨60,42,129665227,363998887⟩ := move_good p1391 60

set_option maxRecDepth 30000 in
private theorem p1426 : Good weight ⟨60,43,138729579,367731158⟩ := move_good p1392 60

set_option maxRecDepth 30000 in
private theorem p1427 : Good weight ⟨60,44,151927127,370971976⟩ := move_good p1393 60

set_option maxRecDepth 30000 in
private theorem p1428 : Good weight ⟨60,45,164657373,373913275⟩ := move_good p1394 60

set_option maxRecDepth 30000 in
private theorem p1429 : Good weight ⟨60,46,180312373,376444830⟩ := move_good p1395 60

set_option maxRecDepth 30000 in
private theorem p1430 : Good weight ⟨60,47,194581628,378611020⟩ := move_good p1396 60

set_option maxRecDepth 30000 in
private theorem p1431 : Good weight ⟨60,48,210785443,380664705⟩ := move_good p1397 60

set_option maxRecDepth 30000 in
private theorem p1432 : Good weight ⟨60,11,1796974,171888318⟩ := FourthSuffixBank.Cert.stage60 (11,1796974,171888318) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p1433 : Good weight ⟨60,49,212128782,382220126⟩ := by
  have eq : flip weight ⟨60,11,1796974,171888318⟩ = ⟨60,49,212128782,382220126⟩ := by decide +kernel
  exact eq ▸ flip_good p1432

set_option maxRecDepth 30000 in
private theorem p1434 : Good weight ⟨60,15,10103825,240716702⟩ := join_good p1365 p1398

set_option maxRecDepth 30000 in
private theorem p1435 : Good weight ⟨60,16,13045124,256371702⟩ := join_good p1366 p1399

set_option maxRecDepth 30000 in
private theorem p1436 : Good weight ⟨60,17,16285942,269101948⟩ := join_good p1367 p1400

set_option maxRecDepth 30000 in
private theorem p1437 : Good weight ⟨60,18,20018213,282299496⟩ := join_good p1368 p1401

set_option maxRecDepth 30000 in
private theorem p1438 : Good weight ⟨60,19,24295820,291363848⟩ := join_good p1369 p1402

set_option maxRecDepth 30000 in
private theorem p1439 : Good weight ⟨60,20,28674163,303208652⟩ := join_good p1370 p1403

set_option maxRecDepth 30000 in
private theorem p1440 : Good weight ⟨60,21,7752688,312148825⟩ := join_good p1371 p1404

set_option maxRecDepth 30000 in
private theorem p1441 : Good weight ⟨60,22,9918878,319625673⟩ := join_good p1372 p1405

set_option maxRecDepth 30000 in
private theorem p1442 : Good weight ⟨60,23,12450433,327678012⟩ := join_good p1373 p1406

set_option maxRecDepth 30000 in
private theorem p1443 : Good weight ⟨60,24,15391732,334325783⟩ := join_good p1374 p1407

set_option maxRecDepth 30000 in
private theorem p1444 : Good weight ⟨60,25,18632550,339726642⟩ := join_good p1375 p1408

set_option maxRecDepth 30000 in
private theorem p1445 : Good weight ⟨60,26,22364821,346159482⟩ := join_good p1376 p1409

set_option maxRecDepth 30000 in
private theorem p1446 : Good weight ⟨60,27,26642428,351236212⟩ := join_good p1377 p1410

set_option maxRecDepth 30000 in
private theorem p1447 : Good weight ⟨60,28,31114441,355270138⟩ := join_good p1378 p1411

set_option maxRecDepth 30000 in
private theorem p1448 : Good weight ⟨60,29,36659705,335300618⟩ := join_good p1379 p1412

set_option maxRecDepth 30000 in
private theorem p1449 : Good weight ⟨60,30,42440905,341576195⟩ := join_good p1380 p1413

set_option maxRecDepth 30000 in
private theorem p1450 : Good weight ⟨60,31,48716482,347357395⟩ := join_good p1381 p1414

set_option maxRecDepth 30000 in
private theorem p1451 : Good weight ⟨60,32,28746962,352902659⟩ := join_good p1382 p1415

set_option maxRecDepth 30000 in
private theorem p1452 : Good weight ⟨60,33,32780888,357374672⟩ := join_good p1383 p1416

set_option maxRecDepth 30000 in
private theorem p1453 : Good weight ⟨60,34,37857618,361652279⟩ := join_good p1384 p1417

set_option maxRecDepth 30000 in
private theorem p1454 : Good weight ⟨60,35,44290458,365384550⟩ := join_good p1385 p1418

set_option maxRecDepth 30000 in
private theorem p1455 : Good weight ⟨60,36,49691317,368625368⟩ := join_good p1386 p1419

set_option maxRecDepth 30000 in
private theorem p1456 : Good weight ⟨60,37,56339088,371566667⟩ := join_good p1387 p1420

set_option maxRecDepth 30000 in
private theorem p1457 : Good weight ⟨60,38,64391427,374098222⟩ := join_good p1388 p1421

set_option maxRecDepth 30000 in
private theorem p1458 : Good weight ⟨60,39,71868275,376264412⟩ := join_good p1389 p1422

set_option maxRecDepth 30000 in
private theorem p1459 : Good weight ⟨60,40,80808448,355342937⟩ := join_good p1390 p1423

set_option maxRecDepth 30000 in
private theorem p1460 : Good weight ⟨60,41,92653252,359721280⟩ := join_good p1391 p1424

set_option maxRecDepth 30000 in
private theorem p1461 : Good weight ⟨60,42,101717604,363998887⟩ := join_good p1392 p1425

set_option maxRecDepth 30000 in
private theorem p1462 : Good weight ⟨60,43,114915152,367731158⟩ := join_good p1393 p1426

set_option maxRecDepth 30000 in
private theorem p1463 : Good weight ⟨60,44,127645398,370971976⟩ := join_good p1394 p1427

set_option maxRecDepth 30000 in
private theorem p1464 : Good weight ⟨60,45,143300398,373913275⟩ := join_good p1395 p1428

set_option maxRecDepth 30000 in
private theorem p1465 : Good weight ⟨60,46,157569653,376444830⟩ := join_good p1396 p1429

set_option maxRecDepth 30000 in
private theorem p1466 : Good weight ⟨60,47,173773468,378611020⟩ := join_good p1397 p1430

set_option maxRecDepth 30000 in
private theorem p1467 : Good weight ⟨60,48,193047592,380664705⟩ := join_good p1363 p1431

set_option maxRecDepth 30000 in
private theorem p1468 : Good weight ⟨61,16,49082791,279695668⟩ := move_good p1434 61

set_option maxRecDepth 30000 in
private theorem p1469 : Good weight ⟨61,17,52024090,295350668⟩ := move_good p1435 61

set_option maxRecDepth 30000 in
private theorem p1470 : Good weight ⟨61,18,55264908,308080914⟩ := move_good p1436 61

set_option maxRecDepth 30000 in
private theorem p1471 : Good weight ⟨61,19,58997179,321278462⟩ := move_good p1437 61

set_option maxRecDepth 30000 in
private theorem p1472 : Good weight ⟨61,20,63274786,330342814⟩ := move_good p1438 61

set_option maxRecDepth 30000 in
private theorem p1473 : Good weight ⟨61,21,67653129,342187618⟩ := move_good p1439 61

set_option maxRecDepth 30000 in
private theorem p1474 : Good weight ⟨61,22,46731654,351127791⟩ := move_good p1440 61

set_option maxRecDepth 30000 in
private theorem p1475 : Good weight ⟨61,23,48897844,358604639⟩ := move_good p1441 61

set_option maxRecDepth 30000 in
private theorem p1476 : Good weight ⟨61,24,51429399,366656978⟩ := move_good p1442 61

set_option maxRecDepth 30000 in
private theorem p1477 : Good weight ⟨61,25,54370698,373304749⟩ := move_good p1443 61

set_option maxRecDepth 30000 in
private theorem p1478 : Good weight ⟨61,26,57611516,378705608⟩ := move_good p1444 61

set_option maxRecDepth 30000 in
private theorem p1479 : Good weight ⟨61,27,61343787,385138448⟩ := move_good p1445 61

set_option maxRecDepth 30000 in
private theorem p1480 : Good weight ⟨61,28,65621394,390215178⟩ := move_good p1446 61

set_option maxRecDepth 30000 in
private theorem p1481 : Good weight ⟨61,29,70093407,394249104⟩ := move_good p1447 61

set_option maxRecDepth 30000 in
private theorem p1482 : Good weight ⟨61,30,75638671,374279584⟩ := move_good p1448 61

set_option maxRecDepth 30000 in
private theorem p1483 : Good weight ⟨61,31,81419871,380555161⟩ := move_good p1449 61

set_option maxRecDepth 30000 in
private theorem p1484 : Good weight ⟨61,32,87695448,386336361⟩ := move_good p1450 61

set_option maxRecDepth 30000 in
private theorem p1485 : Good weight ⟨61,33,67725928,391881625⟩ := move_good p1451 61

set_option maxRecDepth 30000 in
private theorem p1486 : Good weight ⟨61,34,71759854,396353638⟩ := move_good p1452 61

set_option maxRecDepth 30000 in
private theorem p1487 : Good weight ⟨61,35,76836584,400631245⟩ := move_good p1453 61

set_option maxRecDepth 30000 in
private theorem p1488 : Good weight ⟨61,36,83269424,404363516⟩ := move_good p1454 61

set_option maxRecDepth 30000 in
private theorem p1489 : Good weight ⟨61,37,88670283,407604334⟩ := move_good p1455 61

set_option maxRecDepth 30000 in
private theorem p1490 : Good weight ⟨61,38,95318054,410545633⟩ := move_good p1456 61

set_option maxRecDepth 30000 in
private theorem p1491 : Good weight ⟨61,39,103370393,413077188⟩ := move_good p1457 61

set_option maxRecDepth 30000 in
private theorem p1492 : Good weight ⟨61,40,110847241,415243378⟩ := move_good p1458 61

set_option maxRecDepth 30000 in
private theorem p1493 : Good weight ⟨61,41,119787414,394321903⟩ := move_good p1459 61

set_option maxRecDepth 30000 in
private theorem p1494 : Good weight ⟨61,42,131632218,398700246⟩ := move_good p1460 61

set_option maxRecDepth 30000 in
private theorem p1495 : Good weight ⟨61,43,140696570,402977853⟩ := move_good p1461 61

set_option maxRecDepth 30000 in
private theorem p1496 : Good weight ⟨61,44,153894118,406710124⟩ := move_good p1462 61

set_option maxRecDepth 30000 in
private theorem p1497 : Good weight ⟨61,45,166624364,409950942⟩ := move_good p1463 61

set_option maxRecDepth 30000 in
private theorem p1498 : Good weight ⟨61,46,182279364,412892241⟩ := move_good p1464 61

set_option maxRecDepth 30000 in
private theorem p1499 : Good weight ⟨61,47,196548619,415423796⟩ := move_good p1465 61

set_option maxRecDepth 30000 in
private theorem p1500 : Good weight ⟨61,48,212752434,417589986⟩ := move_good p1466 61

set_option maxRecDepth 30000 in
private theorem p1501 : Good weight ⟨61,49,232026558,419643671⟩ := move_good p1467 61

set_option maxRecDepth 30000 in
private theorem p1502 : Good weight ⟨61,11,1796974,186235927⟩ := FourthSuffixBank.Cert.stage61 (11,1796974,186235927) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p1503 : Good weight ⟨61,50,236760139,421199092⟩ := by
  have eq : flip weight ⟨61,11,1796974,186235927⟩ = ⟨61,50,236760139,421199092⟩ := by decide +kernel
  exact eq ▸ flip_good p1502

set_option maxRecDepth 30000 in
private theorem p1504 : Good weight ⟨61,16,13045124,279695668⟩ := join_good p1435 p1468

set_option maxRecDepth 30000 in
private theorem p1505 : Good weight ⟨61,17,16285942,295350668⟩ := join_good p1436 p1469

set_option maxRecDepth 30000 in
private theorem p1506 : Good weight ⟨61,18,20018213,308080914⟩ := join_good p1437 p1470

set_option maxRecDepth 30000 in
private theorem p1507 : Good weight ⟨61,19,24295820,321278462⟩ := join_good p1438 p1471

set_option maxRecDepth 30000 in
private theorem p1508 : Good weight ⟨61,20,28674163,330342814⟩ := join_good p1439 p1472

set_option maxRecDepth 30000 in
private theorem p1509 : Good weight ⟨61,21,7752688,342187618⟩ := join_good p1440 p1473

set_option maxRecDepth 30000 in
private theorem p1510 : Good weight ⟨61,22,9918878,351127791⟩ := join_good p1441 p1474

set_option maxRecDepth 30000 in
private theorem p1511 : Good weight ⟨61,23,12450433,358604639⟩ := join_good p1442 p1475

set_option maxRecDepth 30000 in
private theorem p1512 : Good weight ⟨61,24,15391732,366656978⟩ := join_good p1443 p1476

set_option maxRecDepth 30000 in
private theorem p1513 : Good weight ⟨61,25,18632550,373304749⟩ := join_good p1444 p1477

set_option maxRecDepth 30000 in
private theorem p1514 : Good weight ⟨61,26,22364821,378705608⟩ := join_good p1445 p1478

set_option maxRecDepth 30000 in
private theorem p1515 : Good weight ⟨61,27,26642428,385138448⟩ := join_good p1446 p1479

set_option maxRecDepth 30000 in
private theorem p1516 : Good weight ⟨61,28,31114441,390215178⟩ := join_good p1447 p1480

set_option maxRecDepth 30000 in
private theorem p1517 : Good weight ⟨61,29,36659705,394249104⟩ := join_good p1448 p1481

set_option maxRecDepth 30000 in
private theorem p1518 : Good weight ⟨61,30,42440905,374279584⟩ := join_good p1449 p1482

set_option maxRecDepth 30000 in
private theorem p1519 : Good weight ⟨61,31,48716482,380555161⟩ := join_good p1450 p1483

set_option maxRecDepth 30000 in
private theorem p1520 : Good weight ⟨61,32,28746962,386336361⟩ := join_good p1451 p1484

set_option maxRecDepth 30000 in
private theorem p1521 : Good weight ⟨61,33,32780888,391881625⟩ := join_good p1452 p1485

set_option maxRecDepth 30000 in
private theorem p1522 : Good weight ⟨61,34,37857618,396353638⟩ := join_good p1453 p1486

set_option maxRecDepth 30000 in
private theorem p1523 : Good weight ⟨61,35,44290458,400631245⟩ := join_good p1454 p1487

set_option maxRecDepth 30000 in
private theorem p1524 : Good weight ⟨61,36,49691317,404363516⟩ := join_good p1455 p1488

set_option maxRecDepth 30000 in
private theorem p1525 : Good weight ⟨61,37,56339088,407604334⟩ := join_good p1456 p1489

set_option maxRecDepth 30000 in
private theorem p1526 : Good weight ⟨61,38,64391427,410545633⟩ := join_good p1457 p1490

set_option maxRecDepth 30000 in
private theorem p1527 : Good weight ⟨61,39,71868275,413077188⟩ := join_good p1458 p1491

set_option maxRecDepth 30000 in
private theorem p1528 : Good weight ⟨61,40,80808448,415243378⟩ := join_good p1459 p1492

set_option maxRecDepth 30000 in
private theorem p1529 : Good weight ⟨61,41,92653252,394321903⟩ := join_good p1460 p1493

set_option maxRecDepth 30000 in
private theorem p1530 : Good weight ⟨61,42,101717604,398700246⟩ := join_good p1461 p1494

set_option maxRecDepth 30000 in
private theorem p1531 : Good weight ⟨61,43,114915152,402977853⟩ := join_good p1462 p1495

set_option maxRecDepth 30000 in
private theorem p1532 : Good weight ⟨61,44,127645398,406710124⟩ := join_good p1463 p1496

set_option maxRecDepth 30000 in
private theorem p1533 : Good weight ⟨61,45,143300398,409950942⟩ := join_good p1464 p1497

set_option maxRecDepth 30000 in
private theorem p1534 : Good weight ⟨61,46,157569653,412892241⟩ := join_good p1465 p1498

set_option maxRecDepth 30000 in
private theorem p1535 : Good weight ⟨61,47,173773468,415423796⟩ := join_good p1466 p1499

set_option maxRecDepth 30000 in
private theorem p1536 : Good weight ⟨61,48,193047592,417589986⟩ := join_good p1467 p1500

set_option maxRecDepth 30000 in
private theorem p1537 : Good weight ⟨61,49,212128782,419643671⟩ := join_good p1433 p1501

set_option maxRecDepth 30000 in
private theorem p1538 : Good weight ⟨62,17,53036478,319687022⟩ := move_good p1504 62

set_option maxRecDepth 30000 in
private theorem p1539 : Good weight ⟨62,18,56277296,335342022⟩ := move_good p1505 62

set_option maxRecDepth 30000 in
private theorem p1540 : Good weight ⟨62,19,60009567,348072268⟩ := move_good p1506 62

set_option maxRecDepth 30000 in
private theorem p1541 : Good weight ⟨62,20,64287174,361269816⟩ := move_good p1507 62

set_option maxRecDepth 30000 in
private theorem p1542 : Good weight ⟨62,21,68665517,370334168⟩ := move_good p1508 62

set_option maxRecDepth 30000 in
private theorem p1543 : Good weight ⟨62,22,47744042,382178972⟩ := move_good p1509 62

set_option maxRecDepth 30000 in
private theorem p1544 : Good weight ⟨62,23,49910232,391119145⟩ := move_good p1510 62

set_option maxRecDepth 30000 in
private theorem p1545 : Good weight ⟨62,24,52441787,398595993⟩ := move_good p1511 62

set_option maxRecDepth 30000 in
private theorem p1546 : Good weight ⟨62,25,55383086,406648332⟩ := move_good p1512 62

set_option maxRecDepth 30000 in
private theorem p1547 : Good weight ⟨62,26,58623904,413296103⟩ := move_good p1513 62

set_option maxRecDepth 30000 in
private theorem p1548 : Good weight ⟨62,27,62356175,418696962⟩ := move_good p1514 62

set_option maxRecDepth 30000 in
private theorem p1549 : Good weight ⟨62,28,66633782,425129802⟩ := move_good p1515 62

set_option maxRecDepth 30000 in
private theorem p1550 : Good weight ⟨62,29,71105795,430206532⟩ := move_good p1516 62

set_option maxRecDepth 30000 in
private theorem p1551 : Good weight ⟨62,30,76651059,434240458⟩ := move_good p1517 62

set_option maxRecDepth 30000 in
private theorem p1552 : Good weight ⟨62,31,82432259,414270938⟩ := move_good p1518 62

set_option maxRecDepth 30000 in
private theorem p1553 : Good weight ⟨62,32,88707836,420546515⟩ := move_good p1519 62

set_option maxRecDepth 30000 in
private theorem p1554 : Good weight ⟨62,33,68738316,426327715⟩ := move_good p1520 62

set_option maxRecDepth 30000 in
private theorem p1555 : Good weight ⟨62,34,72772242,431872979⟩ := move_good p1521 62

set_option maxRecDepth 30000 in
private theorem p1556 : Good weight ⟨62,35,77848972,436344992⟩ := move_good p1522 62

set_option maxRecDepth 30000 in
private theorem p1557 : Good weight ⟨62,36,84281812,440622599⟩ := move_good p1523 62

set_option maxRecDepth 30000 in
private theorem p1558 : Good weight ⟨62,37,89682671,444354870⟩ := move_good p1524 62

set_option maxRecDepth 30000 in
private theorem p1559 : Good weight ⟨62,38,96330442,447595688⟩ := move_good p1525 62

set_option maxRecDepth 30000 in
private theorem p1560 : Good weight ⟨62,39,104382781,450536987⟩ := move_good p1526 62

set_option maxRecDepth 30000 in
private theorem p1561 : Good weight ⟨62,40,111859629,453068542⟩ := move_good p1527 62

set_option maxRecDepth 30000 in
private theorem p1562 : Good weight ⟨62,41,120799802,455234732⟩ := move_good p1528 62

set_option maxRecDepth 30000 in
private theorem p1563 : Good weight ⟨62,42,132644606,434313257⟩ := move_good p1529 62

set_option maxRecDepth 30000 in
private theorem p1564 : Good weight ⟨62,43,141708958,438691600⟩ := move_good p1530 62

set_option maxRecDepth 30000 in
private theorem p1565 : Good weight ⟨62,44,154906506,442969207⟩ := move_good p1531 62

set_option maxRecDepth 30000 in
private theorem p1566 : Good weight ⟨62,45,167636752,446701478⟩ := move_good p1532 62

set_option maxRecDepth 30000 in
private theorem p1567 : Good weight ⟨62,46,183291752,449942296⟩ := move_good p1533 62

set_option maxRecDepth 30000 in
private theorem p1568 : Good weight ⟨62,47,197561007,452883595⟩ := move_good p1534 62

set_option maxRecDepth 30000 in
private theorem p1569 : Good weight ⟨62,48,213764822,455415150⟩ := move_good p1535 62

set_option maxRecDepth 30000 in
private theorem p1570 : Good weight ⟨62,49,233038946,457581340⟩ := move_good p1536 62

set_option maxRecDepth 30000 in
private theorem p1571 : Good weight ⟨62,50,252120136,459635025⟩ := move_good p1537 62

set_option maxRecDepth 30000 in
private theorem p1572 : Good weight ⟨62,11,1796974,202931593⟩ := FourthSuffixBank.Cert.stage62 (11,1796974,202931593) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem p1573 : Good weight ⟨62,51,260055827,461190446⟩ := by
  have eq : flip weight ⟨62,11,1796974,202931593⟩ = ⟨62,51,260055827,461190446⟩ := by decide +kernel
  exact eq ▸ flip_good p1572

set_option maxRecDepth 30000 in
private theorem p1574 : Good weight ⟨62,17,16285942,319687022⟩ := join_good p1505 p1538

set_option maxRecDepth 30000 in
private theorem p1575 : Good weight ⟨62,18,20018213,335342022⟩ := join_good p1506 p1539

set_option maxRecDepth 30000 in
private theorem p1576 : Good weight ⟨62,19,24295820,348072268⟩ := join_good p1507 p1540

set_option maxRecDepth 30000 in
private theorem p1577 : Good weight ⟨62,20,28674163,361269816⟩ := join_good p1508 p1541

set_option maxRecDepth 30000 in
private theorem p1578 : Good weight ⟨62,21,7752688,370334168⟩ := join_good p1509 p1542

set_option maxRecDepth 30000 in
private theorem p1579 : Good weight ⟨62,22,9918878,382178972⟩ := join_good p1510 p1543

set_option maxRecDepth 30000 in
private theorem p1580 : Good weight ⟨62,23,12450433,391119145⟩ := join_good p1511 p1544

set_option maxRecDepth 30000 in
private theorem p1581 : Good weight ⟨62,24,15391732,398595993⟩ := join_good p1512 p1545

set_option maxRecDepth 30000 in
private theorem p1582 : Good weight ⟨62,25,18632550,406648332⟩ := join_good p1513 p1546

set_option maxRecDepth 30000 in
private theorem p1583 : Good weight ⟨62,26,22364821,413296103⟩ := join_good p1514 p1547

set_option maxRecDepth 30000 in
private theorem p1584 : Good weight ⟨62,27,26642428,418696962⟩ := join_good p1515 p1548

set_option maxRecDepth 30000 in
private theorem p1585 : Good weight ⟨62,28,31114441,425129802⟩ := join_good p1516 p1549

set_option maxRecDepth 30000 in
private theorem p1586 : Good weight ⟨62,29,36659705,430206532⟩ := join_good p1517 p1550

set_option maxRecDepth 30000 in
private theorem p1587 : Good weight ⟨62,30,42440905,434240458⟩ := join_good p1518 p1551

set_option maxRecDepth 30000 in
private theorem p1588 : Good weight ⟨62,31,48716482,414270938⟩ := join_good p1519 p1552

set_option maxRecDepth 30000 in
private theorem p1589 : Good weight ⟨62,32,28746962,420546515⟩ := join_good p1520 p1553

set_option maxRecDepth 30000 in
private theorem p1590 : Good weight ⟨62,33,32780888,426327715⟩ := join_good p1521 p1554

set_option maxRecDepth 30000 in
private theorem p1591 : Good weight ⟨62,34,37857618,431872979⟩ := join_good p1522 p1555

set_option maxRecDepth 30000 in
private theorem p1592 : Good weight ⟨62,35,44290458,436344992⟩ := join_good p1523 p1556

set_option maxRecDepth 30000 in
private theorem p1593 : Good weight ⟨62,36,49691317,440622599⟩ := join_good p1524 p1557

set_option maxRecDepth 30000 in
private theorem p1594 : Good weight ⟨62,37,56339088,444354870⟩ := join_good p1525 p1558

set_option maxRecDepth 30000 in
private theorem p1595 : Good weight ⟨62,38,64391427,447595688⟩ := join_good p1526 p1559

set_option maxRecDepth 30000 in
private theorem p1596 : Good weight ⟨62,39,71868275,450536987⟩ := join_good p1527 p1560

set_option maxRecDepth 30000 in
private theorem p1597 : Good weight ⟨62,40,80808448,453068542⟩ := join_good p1528 p1561

set_option maxRecDepth 30000 in
private theorem p1598 : Good weight ⟨62,41,92653252,455234732⟩ := join_good p1529 p1562

set_option maxRecDepth 30000 in
private theorem p1599 : Good weight ⟨62,42,101717604,434313257⟩ := join_good p1530 p1563

set_option maxRecDepth 30000 in
private theorem p1600 : Good weight ⟨62,43,114915152,438691600⟩ := join_good p1531 p1564

set_option maxRecDepth 30000 in
private theorem p1601 : Good weight ⟨62,44,127645398,442969207⟩ := join_good p1532 p1565

set_option maxRecDepth 30000 in
private theorem p1602 : Good weight ⟨62,45,143300398,446701478⟩ := join_good p1533 p1566

set_option maxRecDepth 30000 in
private theorem p1603 : Good weight ⟨62,46,157569653,449942296⟩ := join_good p1534 p1567

set_option maxRecDepth 30000 in
private theorem p1604 : Good weight ⟨62,47,173773468,452883595⟩ := join_good p1535 p1568

set_option maxRecDepth 30000 in
private theorem p1605 : Good weight ⟨62,48,193047592,455415150⟩ := join_good p1536 p1569

set_option maxRecDepth 30000 in
private theorem p1606 : Good weight ⟨62,49,212128782,457581340⟩ := join_good p1537 p1570

set_option maxRecDepth 30000 in
private theorem p1607 : Good weight ⟨62,50,236760139,459635025⟩ := join_good p1503 p1571

set_option maxRecDepth 30000 in
private theorem p1608 : Good weight ⟨63,18,58361105,361762185⟩ := move_good p1574 63

set_option maxRecDepth 30000 in
private theorem p1609 : Good weight ⟨63,19,62093376,377417185⟩ := move_good p1575 63

set_option maxRecDepth 30000 in
private theorem p1610 : Good weight ⟨63,20,66370983,390147431⟩ := move_good p1576 63

set_option maxRecDepth 30000 in
private theorem p1611 : Good weight ⟨63,21,70749326,403344979⟩ := move_good p1577 63

set_option maxRecDepth 30000 in
private theorem p1612 : Good weight ⟨63,22,49827851,412409331⟩ := move_good p1578 63

set_option maxRecDepth 30000 in
private theorem p1613 : Good weight ⟨63,23,51994041,424254135⟩ := move_good p1579 63

set_option maxRecDepth 30000 in
private theorem p1614 : Good weight ⟨63,24,54525596,433194308⟩ := move_good p1580 63

set_option maxRecDepth 30000 in
private theorem p1615 : Good weight ⟨63,25,57466895,440671156⟩ := move_good p1581 63

set_option maxRecDepth 30000 in
private theorem p1616 : Good weight ⟨63,26,60707713,448723495⟩ := move_good p1582 63

set_option maxRecDepth 30000 in
private theorem p1617 : Good weight ⟨63,27,64439984,455371266⟩ := move_good p1583 63

set_option maxRecDepth 30000 in
private theorem p1618 : Good weight ⟨63,28,68717591,460772125⟩ := move_good p1584 63

set_option maxRecDepth 30000 in
private theorem p1619 : Good weight ⟨63,29,73189604,467204965⟩ := move_good p1585 63

set_option maxRecDepth 30000 in
private theorem p1620 : Good weight ⟨63,30,78734868,472281695⟩ := move_good p1586 63

set_option maxRecDepth 30000 in
private theorem p1621 : Good weight ⟨63,31,84516068,476315621⟩ := move_good p1587 63

set_option maxRecDepth 30000 in
private theorem p1622 : Good weight ⟨63,32,90791645,456346101⟩ := move_good p1588 63

set_option maxRecDepth 30000 in
private theorem p1623 : Good weight ⟨63,33,70822125,462621678⟩ := move_good p1589 63

set_option maxRecDepth 30000 in
private theorem p1624 : Good weight ⟨63,34,74856051,468402878⟩ := move_good p1590 63

set_option maxRecDepth 30000 in
private theorem p1625 : Good weight ⟨63,35,79932781,473948142⟩ := move_good p1591 63

set_option maxRecDepth 30000 in
private theorem p1626 : Good weight ⟨63,36,86365621,478420155⟩ := move_good p1592 63

set_option maxRecDepth 30000 in
private theorem p1627 : Good weight ⟨63,37,91766480,482697762⟩ := move_good p1593 63

set_option maxRecDepth 30000 in
private theorem p1628 : Good weight ⟨63,38,98414251,486430033⟩ := move_good p1594 63

set_option maxRecDepth 30000 in
private theorem p1629 : Good weight ⟨63,39,106466590,489670851⟩ := move_good p1595 63

set_option maxRecDepth 30000 in
private theorem p1630 : Good weight ⟨63,40,113943438,492612150⟩ := move_good p1596 63

set_option maxRecDepth 30000 in
private theorem p1631 : Good weight ⟨63,41,122883611,495143705⟩ := move_good p1597 63

set_option maxRecDepth 30000 in
private theorem p1632 : Good weight ⟨63,42,134728415,497309895⟩ := move_good p1598 63

set_option maxRecDepth 30000 in
private theorem p1633 : Good weight ⟨63,43,143792767,476388420⟩ := move_good p1599 63

set_option maxRecDepth 30000 in
private theorem p1634 : Good weight ⟨63,44,156990315,480766763⟩ := move_good p1600 63

set_option maxRecDepth 30000 in
private theorem p1635 : Good weight ⟨63,45,169720561,485044370⟩ := move_good p1601 63

set_option maxRecDepth 30000 in
private theorem p1636 : Good weight ⟨63,46,185375561,488776641⟩ := move_good p1602 63

set_option maxRecDepth 30000 in
private theorem p1637 : Good weight ⟨63,47,199644816,492017459⟩ := move_good p1603 63

set_option maxRecDepth 30000 in
private theorem p1638 : Good weight ⟨63,48,215848631,494958758⟩ := move_good p1604 63

set_option maxRecDepth 30000 in
private theorem p1639 : Good weight ⟨63,49,235122755,497490313⟩ := move_good p1605 63

set_option maxRecDepth 30000 in
private theorem p1640 : Good weight ⟨63,50,254203945,499656503⟩ := move_good p1606 63

set_option maxRecDepth 30000 in
private theorem p1641 : Good weight ⟨63,51,278835302,501710188⟩ := move_good p1607 63

set_option maxRecDepth 30000 in
private theorem p1642 : Good weight ⟨63,18,20018213,361762185⟩ := join_good p1575 p1608

set_option maxRecDepth 30000 in
private theorem p1643 : Good weight ⟨63,19,24295820,377417185⟩ := join_good p1576 p1609

set_option maxRecDepth 30000 in
private theorem p1644 : Good weight ⟨63,20,28674163,390147431⟩ := join_good p1577 p1610

set_option maxRecDepth 30000 in
private theorem p1645 : Good weight ⟨63,21,7752688,403344979⟩ := join_good p1578 p1611

set_option maxRecDepth 30000 in
private theorem p1646 : Good weight ⟨63,22,9918878,412409331⟩ := join_good p1579 p1612

set_option maxRecDepth 30000 in
private theorem p1647 : Good weight ⟨63,23,12450433,424254135⟩ := join_good p1580 p1613

set_option maxRecDepth 30000 in
private theorem p1648 : Good weight ⟨63,24,15391732,433194308⟩ := join_good p1581 p1614

set_option maxRecDepth 30000 in
private theorem p1649 : Good weight ⟨63,25,18632550,440671156⟩ := join_good p1582 p1615

set_option maxRecDepth 30000 in
private theorem p1650 : Good weight ⟨63,26,22364821,448723495⟩ := join_good p1583 p1616

set_option maxRecDepth 30000 in
private theorem p1651 : Good weight ⟨63,27,26642428,455371266⟩ := join_good p1584 p1617

set_option maxRecDepth 30000 in
private theorem p1652 : Good weight ⟨63,28,31114441,460772125⟩ := join_good p1585 p1618

set_option maxRecDepth 30000 in
private theorem p1653 : Good weight ⟨63,29,36659705,467204965⟩ := join_good p1586 p1619

set_option maxRecDepth 30000 in
private theorem p1654 : Good weight ⟨63,30,42440905,472281695⟩ := join_good p1587 p1620

set_option maxRecDepth 30000 in
private theorem p1655 : Good weight ⟨63,31,48716482,476315621⟩ := join_good p1588 p1621

set_option maxRecDepth 30000 in
private theorem p1656 : Good weight ⟨63,32,28746962,456346101⟩ := join_good p1589 p1622

set_option maxRecDepth 30000 in
private theorem p1657 : Good weight ⟨63,33,32780888,462621678⟩ := join_good p1590 p1623

set_option maxRecDepth 30000 in
private theorem p1658 : Good weight ⟨63,34,37857618,468402878⟩ := join_good p1591 p1624

set_option maxRecDepth 30000 in
private theorem p1659 : Good weight ⟨63,35,44290458,473948142⟩ := join_good p1592 p1625

set_option maxRecDepth 30000 in
private theorem p1660 : Good weight ⟨63,36,49691317,478420155⟩ := join_good p1593 p1626

set_option maxRecDepth 30000 in
private theorem p1661 : Good weight ⟨63,37,56339088,482697762⟩ := join_good p1594 p1627

set_option maxRecDepth 30000 in
private theorem p1662 : Good weight ⟨63,38,64391427,486430033⟩ := join_good p1595 p1628

set_option maxRecDepth 30000 in
private theorem p1663 : Good weight ⟨63,39,71868275,489670851⟩ := join_good p1596 p1629

set_option maxRecDepth 30000 in
private theorem p1664 : Good weight ⟨63,40,80808448,492612150⟩ := join_good p1597 p1630

set_option maxRecDepth 30000 in
private theorem p1665 : Good weight ⟨63,41,92653252,495143705⟩ := join_good p1598 p1631

set_option maxRecDepth 30000 in
private theorem p1666 : Good weight ⟨63,42,101717604,497309895⟩ := join_good p1599 p1632

set_option maxRecDepth 30000 in
private theorem p1667 : Good weight ⟨63,43,114915152,476388420⟩ := join_good p1600 p1633

set_option maxRecDepth 30000 in
private theorem p1668 : Good weight ⟨63,44,127645398,480766763⟩ := join_good p1601 p1634

set_option maxRecDepth 30000 in
private theorem p1669 : Good weight ⟨63,45,143300398,485044370⟩ := join_good p1602 p1635

set_option maxRecDepth 30000 in
private theorem p1670 : Good weight ⟨63,46,157569653,488776641⟩ := join_good p1603 p1636

set_option maxRecDepth 30000 in
private theorem p1671 : Good weight ⟨63,47,173773468,492017459⟩ := join_good p1604 p1637

set_option maxRecDepth 30000 in
private theorem p1672 : Good weight ⟨63,48,193047592,494958758⟩ := join_good p1605 p1638

set_option maxRecDepth 30000 in
private theorem p1673 : Good weight ⟨63,49,212128782,497490313⟩ := join_good p1606 p1639

set_option maxRecDepth 30000 in
private theorem p1674 : Good weight ⟨63,50,236760139,499656503⟩ := join_good p1607 p1640

set_option maxRecDepth 30000 in
private theorem p1675 : Good weight ⟨63,51,260055827,501710188⟩ := join_good p1573 p1641

set_option maxRecDepth 30000 in
private theorem p1676 : Good weight ⟨64,19,70033266,411777238⟩ := move_good p1642 64

set_option maxRecDepth 30000 in
private theorem p1677 : Good weight ⟨64,20,74310873,427432238⟩ := move_good p1643 64

set_option maxRecDepth 30000 in
private theorem p1678 : Good weight ⟨64,21,78689216,440162484⟩ := move_good p1644 64

set_option maxRecDepth 30000 in
private theorem p1679 : Good weight ⟨64,22,57767741,453360032⟩ := move_good p1645 64

set_option maxRecDepth 30000 in
private theorem p1680 : Good weight ⟨64,23,59933931,462424384⟩ := move_good p1646 64

set_option maxRecDepth 30000 in
private theorem p1681 : Good weight ⟨64,24,62465486,474269188⟩ := move_good p1647 64

set_option maxRecDepth 30000 in
private theorem p1682 : Good weight ⟨64,25,65406785,483209361⟩ := move_good p1648 64

set_option maxRecDepth 30000 in
private theorem p1683 : Good weight ⟨64,26,68647603,490686209⟩ := move_good p1649 64

set_option maxRecDepth 30000 in
private theorem p1684 : Good weight ⟨64,27,72379874,498738548⟩ := move_good p1650 64

set_option maxRecDepth 30000 in
private theorem p1685 : Good weight ⟨64,28,76657481,505386319⟩ := move_good p1651 64

set_option maxRecDepth 30000 in
private theorem p1686 : Good weight ⟨64,29,81129494,510787178⟩ := move_good p1652 64

set_option maxRecDepth 30000 in
private theorem p1687 : Good weight ⟨64,30,86674758,517220018⟩ := move_good p1653 64

set_option maxRecDepth 30000 in
private theorem p1688 : Good weight ⟨64,31,92455958,522296748⟩ := move_good p1654 64

set_option maxRecDepth 30000 in
private theorem p1689 : Good weight ⟨64,32,98731535,526330674⟩ := move_good p1655 64

set_option maxRecDepth 30000 in
private theorem p1690 : Good weight ⟨64,33,78762015,506361154⟩ := move_good p1656 64

set_option maxRecDepth 30000 in
private theorem p1691 : Good weight ⟨64,34,82795941,512636731⟩ := move_good p1657 64

set_option maxRecDepth 30000 in
private theorem p1692 : Good weight ⟨64,35,87872671,518417931⟩ := move_good p1658 64

set_option maxRecDepth 30000 in
private theorem p1693 : Good weight ⟨64,36,94305511,523963195⟩ := move_good p1659 64

set_option maxRecDepth 30000 in
private theorem p1694 : Good weight ⟨64,37,99706370,528435208⟩ := move_good p1660 64

set_option maxRecDepth 30000 in
private theorem p1695 : Good weight ⟨64,38,106354141,532712815⟩ := move_good p1661 64

set_option maxRecDepth 30000 in
private theorem p1696 : Good weight ⟨64,39,114406480,536445086⟩ := move_good p1662 64

set_option maxRecDepth 30000 in
private theorem p1697 : Good weight ⟨64,40,121883328,539685904⟩ := move_good p1663 64

set_option maxRecDepth 30000 in
private theorem p1698 : Good weight ⟨64,41,130823501,542627203⟩ := move_good p1664 64

set_option maxRecDepth 30000 in
private theorem p1699 : Good weight ⟨64,42,142668305,545158758⟩ := move_good p1665 64

set_option maxRecDepth 30000 in
private theorem p1700 : Good weight ⟨64,43,151732657,547324948⟩ := move_good p1666 64

set_option maxRecDepth 30000 in
private theorem p1701 : Good weight ⟨64,44,164930205,526403473⟩ := move_good p1667 64

set_option maxRecDepth 30000 in
private theorem p1702 : Good weight ⟨64,45,177660451,530781816⟩ := move_good p1668 64

set_option maxRecDepth 30000 in
private theorem p1703 : Good weight ⟨64,46,193315451,535059423⟩ := move_good p1669 64

set_option maxRecDepth 30000 in
private theorem p1704 : Good weight ⟨64,47,207584706,538791694⟩ := move_good p1670 64

set_option maxRecDepth 30000 in
private theorem p1705 : Good weight ⟨64,48,223788521,542032512⟩ := move_good p1671 64

set_option maxRecDepth 30000 in
private theorem p1706 : Good weight ⟨64,49,243062645,544973811⟩ := move_good p1672 64

set_option maxRecDepth 30000 in
private theorem p1707 : Good weight ⟨64,50,262143835,547505366⟩ := move_good p1673 64

set_option maxRecDepth 30000 in
private theorem p1708 : Good weight ⟨64,51,286775192,549671556⟩ := move_good p1674 64

set_option maxRecDepth 30000 in
private theorem p1709 : Good weight ⟨64,19,24295820,411777238⟩ := join_good p1643 p1676

set_option maxRecDepth 30000 in
private theorem p1710 : Good weight ⟨64,20,28674163,427432238⟩ := join_good p1644 p1677

set_option maxRecDepth 30000 in
private theorem p1711 : Good weight ⟨64,21,7752688,440162484⟩ := join_good p1645 p1678

set_option maxRecDepth 30000 in
private theorem p1712 : Good weight ⟨64,22,9918878,453360032⟩ := join_good p1646 p1679

set_option maxRecDepth 30000 in
private theorem p1713 : Good weight ⟨64,23,12450433,462424384⟩ := join_good p1647 p1680

set_option maxRecDepth 30000 in
private theorem p1714 : Good weight ⟨64,24,15391732,474269188⟩ := join_good p1648 p1681

set_option maxRecDepth 30000 in
private theorem p1715 : Good weight ⟨64,25,18632550,483209361⟩ := join_good p1649 p1682

set_option maxRecDepth 30000 in
private theorem p1716 : Good weight ⟨64,26,22364821,490686209⟩ := join_good p1650 p1683

set_option maxRecDepth 30000 in
private theorem p1717 : Good weight ⟨64,27,26642428,498738548⟩ := join_good p1651 p1684

set_option maxRecDepth 30000 in
private theorem p1718 : Good weight ⟨64,28,31114441,505386319⟩ := join_good p1652 p1685

set_option maxRecDepth 30000 in
private theorem p1719 : Good weight ⟨64,29,36659705,510787178⟩ := join_good p1653 p1686

set_option maxRecDepth 30000 in
private theorem p1720 : Good weight ⟨64,30,42440905,517220018⟩ := join_good p1654 p1687

set_option maxRecDepth 30000 in
private theorem p1721 : Good weight ⟨64,31,48716482,522296748⟩ := join_good p1655 p1688

set_option maxRecDepth 30000 in
private theorem p1722 : Good weight ⟨64,32,28746962,526330674⟩ := join_good p1656 p1689

set_option maxRecDepth 30000 in
private theorem p1723 : Good weight ⟨64,33,32780888,506361154⟩ := join_good p1657 p1690

set_option maxRecDepth 30000 in
private theorem p1724 : Good weight ⟨64,34,37857618,512636731⟩ := join_good p1658 p1691

set_option maxRecDepth 30000 in
private theorem p1725 : Good weight ⟨64,35,44290458,518417931⟩ := join_good p1659 p1692

set_option maxRecDepth 30000 in
private theorem p1726 : Good weight ⟨64,36,49691317,523963195⟩ := join_good p1660 p1693

set_option maxRecDepth 30000 in
private theorem p1727 : Good weight ⟨64,37,56339088,528435208⟩ := join_good p1661 p1694

set_option maxRecDepth 30000 in
private theorem p1728 : Good weight ⟨64,38,64391427,532712815⟩ := join_good p1662 p1695

set_option maxRecDepth 30000 in
private theorem p1729 : Good weight ⟨64,39,71868275,536445086⟩ := join_good p1663 p1696

set_option maxRecDepth 30000 in
private theorem p1730 : Good weight ⟨64,40,80808448,539685904⟩ := join_good p1664 p1697

set_option maxRecDepth 30000 in
private theorem p1731 : Good weight ⟨64,41,92653252,542627203⟩ := join_good p1665 p1698

set_option maxRecDepth 30000 in
private theorem p1732 : Good weight ⟨64,42,101717604,545158758⟩ := join_good p1666 p1699

set_option maxRecDepth 30000 in
private theorem p1733 : Good weight ⟨64,43,114915152,547324948⟩ := join_good p1667 p1700

set_option maxRecDepth 30000 in
private theorem p1734 : Good weight ⟨64,44,127645398,526403473⟩ := join_good p1668 p1701

set_option maxRecDepth 30000 in
private theorem p1735 : Good weight ⟨64,45,143300398,530781816⟩ := join_good p1669 p1702

set_option maxRecDepth 30000 in
private theorem p1736 : Good weight ⟨64,46,157569653,535059423⟩ := join_good p1670 p1703

set_option maxRecDepth 30000 in
private theorem p1737 : Good weight ⟨64,47,173773468,538791694⟩ := join_good p1671 p1704

set_option maxRecDepth 30000 in
private theorem p1738 : Good weight ⟨64,48,193047592,542032512⟩ := join_good p1672 p1705

set_option maxRecDepth 30000 in
private theorem p1739 : Good weight ⟨64,49,212128782,544973811⟩ := join_good p1673 p1706

set_option maxRecDepth 30000 in
private theorem p1740 : Good weight ⟨64,50,236760139,547505366⟩ := join_good p1674 p1707

set_option maxRecDepth 30000 in
private theorem p1741 : Good weight ⟨64,51,260055827,549671556⟩ := join_good p1675 p1708

set_option maxRecDepth 30000 in
private theorem p1742 : Good weight ⟨65,20,78037144,465518562⟩ := move_good p1709 65

set_option maxRecDepth 30000 in
private theorem p1743 : Good weight ⟨65,21,82415487,481173562⟩ := move_good p1710 65

set_option maxRecDepth 30000 in
private theorem p1744 : Good weight ⟨65,22,61494012,493903808⟩ := move_good p1711 65

set_option maxRecDepth 30000 in
private theorem p1745 : Good weight ⟨65,23,63660202,507101356⟩ := move_good p1712 65

set_option maxRecDepth 30000 in
private theorem p1746 : Good weight ⟨65,24,66191757,516165708⟩ := move_good p1713 65

set_option maxRecDepth 30000 in
private theorem p1747 : Good weight ⟨65,25,69133056,528010512⟩ := move_good p1714 65

set_option maxRecDepth 30000 in
private theorem p1748 : Good weight ⟨65,26,72373874,536950685⟩ := move_good p1715 65

set_option maxRecDepth 30000 in
private theorem p1749 : Good weight ⟨65,27,76106145,544427533⟩ := move_good p1716 65

set_option maxRecDepth 30000 in
private theorem p1750 : Good weight ⟨65,28,80383752,552479872⟩ := move_good p1717 65

set_option maxRecDepth 30000 in
private theorem p1751 : Good weight ⟨65,29,84855765,559127643⟩ := move_good p1718 65

set_option maxRecDepth 30000 in
private theorem p1752 : Good weight ⟨65,30,90401029,564528502⟩ := move_good p1719 65

set_option maxRecDepth 30000 in
private theorem p1753 : Good weight ⟨65,31,96182229,570961342⟩ := move_good p1720 65

set_option maxRecDepth 30000 in
private theorem p1754 : Good weight ⟨65,32,102457806,576038072⟩ := move_good p1721 65

set_option maxRecDepth 30000 in
private theorem p1755 : Good weight ⟨65,33,82488286,580071998⟩ := move_good p1722 65

set_option maxRecDepth 30000 in
private theorem p1756 : Good weight ⟨65,34,86522212,560102478⟩ := move_good p1723 65

set_option maxRecDepth 30000 in
private theorem p1757 : Good weight ⟨65,35,91598942,566378055⟩ := move_good p1724 65

set_option maxRecDepth 30000 in
private theorem p1758 : Good weight ⟨65,36,98031782,572159255⟩ := move_good p1725 65

set_option maxRecDepth 30000 in
private theorem p1759 : Good weight ⟨65,37,103432641,577704519⟩ := move_good p1726 65

set_option maxRecDepth 30000 in
private theorem p1760 : Good weight ⟨65,38,110080412,582176532⟩ := move_good p1727 65

set_option maxRecDepth 30000 in
private theorem p1761 : Good weight ⟨65,39,118132751,586454139⟩ := move_good p1728 65

set_option maxRecDepth 30000 in
private theorem p1762 : Good weight ⟨65,40,125609599,590186410⟩ := move_good p1729 65

set_option maxRecDepth 30000 in
private theorem p1763 : Good weight ⟨65,41,134549772,593427228⟩ := move_good p1730 65

set_option maxRecDepth 30000 in
private theorem p1764 : Good weight ⟨65,42,146394576,596368527⟩ := move_good p1731 65

set_option maxRecDepth 30000 in
private theorem p1765 : Good weight ⟨65,43,155458928,598900082⟩ := move_good p1732 65

set_option maxRecDepth 30000 in
private theorem p1766 : Good weight ⟨65,44,168656476,601066272⟩ := move_good p1733 65

set_option maxRecDepth 30000 in
private theorem p1767 : Good weight ⟨65,45,181386722,580144797⟩ := move_good p1734 65

set_option maxRecDepth 30000 in
private theorem p1768 : Good weight ⟨65,46,197041722,584523140⟩ := move_good p1735 65

set_option maxRecDepth 30000 in
private theorem p1769 : Good weight ⟨65,47,211310977,588800747⟩ := move_good p1736 65

set_option maxRecDepth 30000 in
private theorem p1770 : Good weight ⟨65,48,227514792,592533018⟩ := move_good p1737 65

set_option maxRecDepth 30000 in
private theorem p1771 : Good weight ⟨65,49,246788916,595773836⟩ := move_good p1738 65

set_option maxRecDepth 30000 in
private theorem p1772 : Good weight ⟨65,50,265870106,598715135⟩ := move_good p1739 65

set_option maxRecDepth 30000 in
private theorem p1773 : Good weight ⟨65,51,290501463,601246690⟩ := move_good p1740 65

set_option maxRecDepth 30000 in
private theorem p1774 : Good weight ⟨65,20,28674163,465518562⟩ := join_good p1710 p1742

set_option maxRecDepth 30000 in
private theorem p1775 : Good weight ⟨65,21,7752688,481173562⟩ := join_good p1711 p1743

set_option maxRecDepth 30000 in
private theorem p1776 : Good weight ⟨65,22,9918878,493903808⟩ := join_good p1712 p1744

set_option maxRecDepth 30000 in
private theorem p1777 : Good weight ⟨65,23,12450433,507101356⟩ := join_good p1713 p1745

set_option maxRecDepth 30000 in
private theorem p1778 : Good weight ⟨65,24,15391732,516165708⟩ := join_good p1714 p1746

set_option maxRecDepth 30000 in
private theorem p1779 : Good weight ⟨65,25,18632550,528010512⟩ := join_good p1715 p1747

set_option maxRecDepth 30000 in
private theorem p1780 : Good weight ⟨65,26,22364821,536950685⟩ := join_good p1716 p1748

set_option maxRecDepth 30000 in
private theorem p1781 : Good weight ⟨65,27,26642428,544427533⟩ := join_good p1717 p1749

set_option maxRecDepth 30000 in
private theorem p1782 : Good weight ⟨65,28,31114441,552479872⟩ := join_good p1718 p1750

set_option maxRecDepth 30000 in
private theorem p1783 : Good weight ⟨65,29,36659705,559127643⟩ := join_good p1719 p1751

set_option maxRecDepth 30000 in
private theorem p1784 : Good weight ⟨65,30,42440905,564528502⟩ := join_good p1720 p1752

set_option maxRecDepth 30000 in
private theorem p1785 : Good weight ⟨65,31,48716482,570961342⟩ := join_good p1721 p1753

set_option maxRecDepth 30000 in
private theorem p1786 : Good weight ⟨65,32,28746962,576038072⟩ := join_good p1722 p1754

set_option maxRecDepth 30000 in
private theorem p1787 : Good weight ⟨65,33,32780888,580071998⟩ := join_good p1723 p1755

set_option maxRecDepth 30000 in
private theorem p1788 : Good weight ⟨65,34,37857618,560102478⟩ := join_good p1724 p1756

set_option maxRecDepth 30000 in
private theorem p1789 : Good weight ⟨65,35,44290458,566378055⟩ := join_good p1725 p1757

set_option maxRecDepth 30000 in
private theorem p1790 : Good weight ⟨65,36,49691317,572159255⟩ := join_good p1726 p1758

set_option maxRecDepth 30000 in
private theorem p1791 : Good weight ⟨65,37,56339088,577704519⟩ := join_good p1727 p1759

set_option maxRecDepth 30000 in
private theorem p1792 : Good weight ⟨65,38,64391427,582176532⟩ := join_good p1728 p1760

set_option maxRecDepth 30000 in
private theorem p1793 : Good weight ⟨65,39,71868275,586454139⟩ := join_good p1729 p1761

set_option maxRecDepth 30000 in
private theorem p1794 : Good weight ⟨65,40,80808448,590186410⟩ := join_good p1730 p1762

set_option maxRecDepth 30000 in
private theorem p1795 : Good weight ⟨65,41,92653252,593427228⟩ := join_good p1731 p1763

set_option maxRecDepth 30000 in
private theorem p1796 : Good weight ⟨65,42,101717604,596368527⟩ := join_good p1732 p1764

set_option maxRecDepth 30000 in
private theorem p1797 : Good weight ⟨65,43,114915152,598900082⟩ := join_good p1733 p1765

set_option maxRecDepth 30000 in
private theorem p1798 : Good weight ⟨65,44,127645398,601066272⟩ := join_good p1734 p1766

set_option maxRecDepth 30000 in
private theorem p1799 : Good weight ⟨65,45,143300398,580144797⟩ := join_good p1735 p1767

set_option maxRecDepth 30000 in
private theorem p1800 : Good weight ⟨65,46,157569653,584523140⟩ := join_good p1736 p1768

set_option maxRecDepth 30000 in
private theorem p1801 : Good weight ⟨65,47,173773468,588800747⟩ := join_good p1737 p1769

set_option maxRecDepth 30000 in
private theorem p1802 : Good weight ⟨65,48,193047592,592533018⟩ := join_good p1738 p1770

set_option maxRecDepth 30000 in
private theorem p1803 : Good weight ⟨65,49,212128782,595773836⟩ := join_good p1739 p1771

set_option maxRecDepth 30000 in
private theorem p1804 : Good weight ⟨65,50,236760139,598715135⟩ := join_good p1740 p1772

set_option maxRecDepth 30000 in
private theorem p1805 : Good weight ⟨65,51,260055827,601246690⟩ := join_good p1741 p1773

set_option maxRecDepth 30000 in
private theorem p1806 : Good weight ⟨66,21,89083860,525928259⟩ := move_good p1774 66

set_option maxRecDepth 30000 in
private theorem p1807 : Good weight ⟨66,22,68162385,541583259⟩ := move_good p1775 66

set_option maxRecDepth 30000 in
private theorem p1808 : Good weight ⟨66,23,70328575,554313505⟩ := move_good p1776 66

set_option maxRecDepth 30000 in
private theorem p1809 : Good weight ⟨66,24,72860130,567511053⟩ := move_good p1777 66

set_option maxRecDepth 30000 in
private theorem p1810 : Good weight ⟨66,25,75801429,576575405⟩ := move_good p1778 66

set_option maxRecDepth 30000 in
private theorem p1811 : Good weight ⟨66,26,79042247,588420209⟩ := move_good p1779 66

set_option maxRecDepth 30000 in
private theorem p1812 : Good weight ⟨66,27,82774518,597360382⟩ := move_good p1780 66

set_option maxRecDepth 30000 in
private theorem p1813 : Good weight ⟨66,28,87052125,604837230⟩ := move_good p1781 66

set_option maxRecDepth 30000 in
private theorem p1814 : Good weight ⟨66,29,91524138,612889569⟩ := move_good p1782 66

set_option maxRecDepth 30000 in
private theorem p1815 : Good weight ⟨66,30,97069402,619537340⟩ := move_good p1783 66

set_option maxRecDepth 30000 in
private theorem p1816 : Good weight ⟨66,31,102850602,624938199⟩ := move_good p1784 66

set_option maxRecDepth 30000 in
private theorem p1817 : Good weight ⟨66,32,109126179,631371039⟩ := move_good p1785 66

set_option maxRecDepth 30000 in
private theorem p1818 : Good weight ⟨66,33,89156659,636447769⟩ := move_good p1786 66

set_option maxRecDepth 30000 in
private theorem p1819 : Good weight ⟨66,34,93190585,640481695⟩ := move_good p1787 66

set_option maxRecDepth 30000 in
private theorem p1820 : Good weight ⟨66,35,98267315,620512175⟩ := move_good p1788 66

set_option maxRecDepth 30000 in
private theorem p1821 : Good weight ⟨66,36,104700155,626787752⟩ := move_good p1789 66

set_option maxRecDepth 30000 in
private theorem p1822 : Good weight ⟨66,37,110101014,632568952⟩ := move_good p1790 66

set_option maxRecDepth 30000 in
private theorem p1823 : Good weight ⟨66,38,116748785,638114216⟩ := move_good p1791 66

set_option maxRecDepth 30000 in
private theorem p1824 : Good weight ⟨66,39,124801124,642586229⟩ := move_good p1792 66

set_option maxRecDepth 30000 in
private theorem p1825 : Good weight ⟨66,40,132277972,646863836⟩ := move_good p1793 66

set_option maxRecDepth 30000 in
private theorem p1826 : Good weight ⟨66,41,141218145,650596107⟩ := move_good p1794 66

set_option maxRecDepth 30000 in
private theorem p1827 : Good weight ⟨66,42,153062949,653836925⟩ := move_good p1795 66

set_option maxRecDepth 30000 in
private theorem p1828 : Good weight ⟨66,43,162127301,656778224⟩ := move_good p1796 66

set_option maxRecDepth 30000 in
private theorem p1829 : Good weight ⟨66,44,175324849,659309779⟩ := move_good p1797 66

set_option maxRecDepth 30000 in
private theorem p1830 : Good weight ⟨66,45,188055095,661475969⟩ := move_good p1798 66

set_option maxRecDepth 30000 in
private theorem p1831 : Good weight ⟨66,46,203710095,640554494⟩ := move_good p1799 66

set_option maxRecDepth 30000 in
private theorem p1832 : Good weight ⟨66,47,217979350,644932837⟩ := move_good p1800 66

set_option maxRecDepth 30000 in
private theorem p1833 : Good weight ⟨66,48,234183165,649210444⟩ := move_good p1801 66

set_option maxRecDepth 30000 in
private theorem p1834 : Good weight ⟨66,49,253457289,652942715⟩ := move_good p1802 66

set_option maxRecDepth 30000 in
private theorem p1835 : Good weight ⟨66,50,272538479,656183533⟩ := move_good p1803 66

set_option maxRecDepth 30000 in
private theorem p1836 : Good weight ⟨66,51,297169836,659124832⟩ := move_good p1804 66

set_option maxRecDepth 30000 in
private theorem p1837 : Good weight ⟨66,21,7752688,525928259⟩ := join_good p1775 p1806

set_option maxRecDepth 30000 in
private theorem p1838 : Good weight ⟨66,22,9918878,541583259⟩ := join_good p1776 p1807

set_option maxRecDepth 30000 in
private theorem p1839 : Good weight ⟨66,23,12450433,554313505⟩ := join_good p1777 p1808

set_option maxRecDepth 30000 in
private theorem p1840 : Good weight ⟨66,24,15391732,567511053⟩ := join_good p1778 p1809

set_option maxRecDepth 30000 in
private theorem p1841 : Good weight ⟨66,25,18632550,576575405⟩ := join_good p1779 p1810

set_option maxRecDepth 30000 in
private theorem p1842 : Good weight ⟨66,26,22364821,588420209⟩ := join_good p1780 p1811

set_option maxRecDepth 30000 in
private theorem p1843 : Good weight ⟨66,27,26642428,597360382⟩ := join_good p1781 p1812

set_option maxRecDepth 30000 in
private theorem p1844 : Good weight ⟨66,28,31114441,604837230⟩ := join_good p1782 p1813

set_option maxRecDepth 30000 in
private theorem p1845 : Good weight ⟨66,29,36659705,612889569⟩ := join_good p1783 p1814

set_option maxRecDepth 30000 in
private theorem p1846 : Good weight ⟨66,30,42440905,619537340⟩ := join_good p1784 p1815

set_option maxRecDepth 30000 in
private theorem p1847 : Good weight ⟨66,31,48716482,624938199⟩ := join_good p1785 p1816

set_option maxRecDepth 30000 in
private theorem p1848 : Good weight ⟨66,32,28746962,631371039⟩ := join_good p1786 p1817

set_option maxRecDepth 30000 in
private theorem p1849 : Good weight ⟨66,33,32780888,636447769⟩ := join_good p1787 p1818

set_option maxRecDepth 30000 in
private theorem p1850 : Good weight ⟨66,34,37857618,640481695⟩ := join_good p1788 p1819

set_option maxRecDepth 30000 in
private theorem p1851 : Good weight ⟨66,35,44290458,620512175⟩ := join_good p1789 p1820

set_option maxRecDepth 30000 in
private theorem p1852 : Good weight ⟨66,36,49691317,626787752⟩ := join_good p1790 p1821

set_option maxRecDepth 30000 in
private theorem p1853 : Good weight ⟨66,37,56339088,632568952⟩ := join_good p1791 p1822

set_option maxRecDepth 30000 in
private theorem p1854 : Good weight ⟨66,38,64391427,638114216⟩ := join_good p1792 p1823

set_option maxRecDepth 30000 in
private theorem p1855 : Good weight ⟨66,39,71868275,642586229⟩ := join_good p1793 p1824

set_option maxRecDepth 30000 in
private theorem p1856 : Good weight ⟨66,40,80808448,646863836⟩ := join_good p1794 p1825

set_option maxRecDepth 30000 in
private theorem p1857 : Good weight ⟨66,41,92653252,650596107⟩ := join_good p1795 p1826

set_option maxRecDepth 30000 in
private theorem p1858 : Good weight ⟨66,42,101717604,653836925⟩ := join_good p1796 p1827

set_option maxRecDepth 30000 in
private theorem p1859 : Good weight ⟨66,43,114915152,656778224⟩ := join_good p1797 p1828

set_option maxRecDepth 30000 in
private theorem p1860 : Good weight ⟨66,44,127645398,659309779⟩ := join_good p1798 p1829

set_option maxRecDepth 30000 in
private theorem p1861 : Good weight ⟨66,45,143300398,661475969⟩ := join_good p1799 p1830

set_option maxRecDepth 30000 in
private theorem p1862 : Good weight ⟨66,46,157569653,640554494⟩ := join_good p1800 p1831

set_option maxRecDepth 30000 in
private theorem p1863 : Good weight ⟨66,47,173773468,644932837⟩ := join_good p1801 p1832

set_option maxRecDepth 30000 in
private theorem p1864 : Good weight ⟨66,48,193047592,649210444⟩ := join_good p1802 p1833

set_option maxRecDepth 30000 in
private theorem p1865 : Good weight ⟨66,49,212128782,652942715⟩ := join_good p1803 p1834

set_option maxRecDepth 30000 in
private theorem p1866 : Good weight ⟨66,50,236760139,656183533⟩ := join_good p1804 p1835

set_option maxRecDepth 30000 in
private theorem p1867 : Good weight ⟨66,51,260055827,659124832⟩ := join_good p1805 p1836

set_option maxRecDepth 30000 in
private theorem p1868 : Good weight ⟨67,22,69567203,587742774⟩ := move_good p1837 67

set_option maxRecDepth 30000 in
private theorem p1869 : Good weight ⟨67,23,71733393,603397774⟩ := move_good p1838 67

set_option maxRecDepth 30000 in
private theorem p1870 : Good weight ⟨67,24,74264948,616128020⟩ := move_good p1839 67

set_option maxRecDepth 30000 in
private theorem p1871 : Good weight ⟨67,25,77206247,629325568⟩ := move_good p1840 67

set_option maxRecDepth 30000 in
private theorem p1872 : Good weight ⟨67,26,80447065,638389920⟩ := move_good p1841 67

set_option maxRecDepth 30000 in
private theorem p1873 : Good weight ⟨67,27,84179336,650234724⟩ := move_good p1842 67

set_option maxRecDepth 30000 in
private theorem p1874 : Good weight ⟨67,28,88456943,659174897⟩ := move_good p1843 67

set_option maxRecDepth 30000 in
private theorem p1875 : Good weight ⟨67,29,92928956,666651745⟩ := move_good p1844 67

set_option maxRecDepth 30000 in
private theorem p1876 : Good weight ⟨67,30,98474220,674704084⟩ := move_good p1845 67

set_option maxRecDepth 30000 in
private theorem p1877 : Good weight ⟨67,31,104255420,681351855⟩ := move_good p1846 67

set_option maxRecDepth 30000 in
private theorem p1878 : Good weight ⟨67,32,110530997,686752714⟩ := move_good p1847 67

set_option maxRecDepth 30000 in
private theorem p1879 : Good weight ⟨67,33,90561477,693185554⟩ := move_good p1848 67

set_option maxRecDepth 30000 in
private theorem p1880 : Good weight ⟨67,34,94595403,698262284⟩ := move_good p1849 67

set_option maxRecDepth 30000 in
private theorem p1881 : Good weight ⟨67,35,99672133,702296210⟩ := move_good p1850 67

set_option maxRecDepth 30000 in
private theorem p1882 : Good weight ⟨67,36,106104973,682326690⟩ := move_good p1851 67

set_option maxRecDepth 30000 in
private theorem p1883 : Good weight ⟨67,37,111505832,688602267⟩ := move_good p1852 67

set_option maxRecDepth 30000 in
private theorem p1884 : Good weight ⟨67,38,118153603,694383467⟩ := move_good p1853 67

set_option maxRecDepth 30000 in
private theorem p1885 : Good weight ⟨67,39,126205942,699928731⟩ := move_good p1854 67

set_option maxRecDepth 30000 in
private theorem p1886 : Good weight ⟨67,40,133682790,704400744⟩ := move_good p1855 67

set_option maxRecDepth 30000 in
private theorem p1887 : Good weight ⟨67,41,142622963,708678351⟩ := move_good p1856 67

set_option maxRecDepth 30000 in
private theorem p1888 : Good weight ⟨67,42,154467767,712410622⟩ := move_good p1857 67

set_option maxRecDepth 30000 in
private theorem p1889 : Good weight ⟨67,43,163532119,715651440⟩ := move_good p1858 67

set_option maxRecDepth 30000 in
private theorem p1890 : Good weight ⟨67,44,176729667,718592739⟩ := move_good p1859 67

set_option maxRecDepth 30000 in
private theorem p1891 : Good weight ⟨67,45,189459913,721124294⟩ := move_good p1860 67

set_option maxRecDepth 30000 in
private theorem p1892 : Good weight ⟨67,46,205114913,723290484⟩ := move_good p1861 67

set_option maxRecDepth 30000 in
private theorem p1893 : Good weight ⟨67,47,219384168,702369009⟩ := move_good p1862 67

set_option maxRecDepth 30000 in
private theorem p1894 : Good weight ⟨67,48,235587983,706747352⟩ := move_good p1863 67

set_option maxRecDepth 30000 in
private theorem p1895 : Good weight ⟨67,49,254862107,711024959⟩ := move_good p1864 67

set_option maxRecDepth 30000 in
private theorem p1896 : Good weight ⟨67,50,273943297,714757230⟩ := move_good p1865 67

set_option maxRecDepth 30000 in
private theorem p1897 : Good weight ⟨67,51,298574654,717998048⟩ := move_good p1866 67

set_option maxRecDepth 30000 in
private theorem p1898 : Good weight ⟨67,22,9918878,587742774⟩ := join_good p1838 p1868

set_option maxRecDepth 30000 in
private theorem p1899 : Good weight ⟨67,23,12450433,603397774⟩ := join_good p1839 p1869

set_option maxRecDepth 30000 in
private theorem p1900 : Good weight ⟨67,24,15391732,616128020⟩ := join_good p1840 p1870

set_option maxRecDepth 30000 in
private theorem p1901 : Good weight ⟨67,25,18632550,629325568⟩ := join_good p1841 p1871

set_option maxRecDepth 30000 in
private theorem p1902 : Good weight ⟨67,26,22364821,638389920⟩ := join_good p1842 p1872

set_option maxRecDepth 30000 in
private theorem p1903 : Good weight ⟨67,27,26642428,650234724⟩ := join_good p1843 p1873

set_option maxRecDepth 30000 in
private theorem p1904 : Good weight ⟨67,28,31114441,659174897⟩ := join_good p1844 p1874

set_option maxRecDepth 30000 in
private theorem p1905 : Good weight ⟨67,29,36659705,666651745⟩ := join_good p1845 p1875

set_option maxRecDepth 30000 in
private theorem p1906 : Good weight ⟨67,30,42440905,674704084⟩ := join_good p1846 p1876

set_option maxRecDepth 30000 in
private theorem p1907 : Good weight ⟨67,31,48716482,681351855⟩ := join_good p1847 p1877

set_option maxRecDepth 30000 in
private theorem p1908 : Good weight ⟨67,32,28746962,686752714⟩ := join_good p1848 p1878

set_option maxRecDepth 30000 in
private theorem p1909 : Good weight ⟨67,33,32780888,693185554⟩ := join_good p1849 p1879

set_option maxRecDepth 30000 in
private theorem p1910 : Good weight ⟨67,34,37857618,698262284⟩ := join_good p1850 p1880

set_option maxRecDepth 30000 in
private theorem p1911 : Good weight ⟨67,35,44290458,702296210⟩ := join_good p1851 p1881

set_option maxRecDepth 30000 in
private theorem p1912 : Good weight ⟨67,36,49691317,682326690⟩ := join_good p1852 p1882

set_option maxRecDepth 30000 in
private theorem p1913 : Good weight ⟨67,37,56339088,688602267⟩ := join_good p1853 p1883

set_option maxRecDepth 30000 in
private theorem p1914 : Good weight ⟨67,38,64391427,694383467⟩ := join_good p1854 p1884

set_option maxRecDepth 30000 in
private theorem p1915 : Good weight ⟨67,39,71868275,699928731⟩ := join_good p1855 p1885

set_option maxRecDepth 30000 in
private theorem p1916 : Good weight ⟨67,40,80808448,704400744⟩ := join_good p1856 p1886

set_option maxRecDepth 30000 in
private theorem p1917 : Good weight ⟨67,41,92653252,708678351⟩ := join_good p1857 p1887

set_option maxRecDepth 30000 in
private theorem p1918 : Good weight ⟨67,42,101717604,712410622⟩ := join_good p1858 p1888

set_option maxRecDepth 30000 in
private theorem p1919 : Good weight ⟨67,43,114915152,715651440⟩ := join_good p1859 p1889

set_option maxRecDepth 30000 in
private theorem p1920 : Good weight ⟨67,44,127645398,718592739⟩ := join_good p1860 p1890

set_option maxRecDepth 30000 in
private theorem p1921 : Good weight ⟨67,45,143300398,721124294⟩ := join_good p1861 p1891

set_option maxRecDepth 30000 in
private theorem p1922 : Good weight ⟨67,46,157569653,723290484⟩ := join_good p1862 p1892

set_option maxRecDepth 30000 in
private theorem p1923 : Good weight ⟨67,47,173773468,702369009⟩ := join_good p1863 p1893

set_option maxRecDepth 30000 in
private theorem p1924 : Good weight ⟨67,48,193047592,706747352⟩ := join_good p1864 p1894

set_option maxRecDepth 30000 in
private theorem p1925 : Good weight ⟨67,49,212128782,711024959⟩ := join_good p1865 p1895

set_option maxRecDepth 30000 in
private theorem p1926 : Good weight ⟨67,50,236760139,714757230⟩ := join_good p1866 p1896

set_option maxRecDepth 30000 in
private theorem p1927 : Good weight ⟨67,51,260055827,717998048⟩ := join_good p1867 p1897

set_option maxRecDepth 30000 in
private theorem p1928 : Good weight ⟨68,23,74616390,652440286⟩ := move_good p1898 68

set_option maxRecDepth 30000 in
private theorem p1929 : Good weight ⟨68,24,77147945,668095286⟩ := move_good p1899 68

set_option maxRecDepth 30000 in
private theorem p1930 : Good weight ⟨68,25,80089244,680825532⟩ := move_good p1900 68

set_option maxRecDepth 30000 in
private theorem p1931 : Good weight ⟨68,26,83330062,694023080⟩ := move_good p1901 68

set_option maxRecDepth 30000 in
private theorem p1932 : Good weight ⟨68,27,87062333,703087432⟩ := move_good p1902 68

set_option maxRecDepth 30000 in
private theorem p1933 : Good weight ⟨68,28,91339940,714932236⟩ := move_good p1903 68

set_option maxRecDepth 30000 in
private theorem p1934 : Good weight ⟨68,29,95811953,723872409⟩ := move_good p1904 68

set_option maxRecDepth 30000 in
private theorem p1935 : Good weight ⟨68,30,101357217,731349257⟩ := move_good p1905 68

set_option maxRecDepth 30000 in
private theorem p1936 : Good weight ⟨68,31,107138417,739401596⟩ := move_good p1906 68

set_option maxRecDepth 30000 in
private theorem p1937 : Good weight ⟨68,32,113413994,746049367⟩ := move_good p1907 68

set_option maxRecDepth 30000 in
private theorem p1938 : Good weight ⟨68,33,93444474,751450226⟩ := move_good p1908 68

set_option maxRecDepth 30000 in
private theorem p1939 : Good weight ⟨68,34,97478400,757883066⟩ := move_good p1909 68

set_option maxRecDepth 30000 in
private theorem p1940 : Good weight ⟨68,35,102555130,762959796⟩ := move_good p1910 68

set_option maxRecDepth 30000 in
private theorem p1941 : Good weight ⟨68,36,108987970,766993722⟩ := move_good p1911 68

set_option maxRecDepth 30000 in
private theorem p1942 : Good weight ⟨68,37,114388829,747024202⟩ := move_good p1912 68

set_option maxRecDepth 30000 in
private theorem p1943 : Good weight ⟨68,38,121036600,753299779⟩ := move_good p1913 68

set_option maxRecDepth 30000 in
private theorem p1944 : Good weight ⟨68,39,129088939,759080979⟩ := move_good p1914 68

set_option maxRecDepth 30000 in
private theorem p1945 : Good weight ⟨68,40,136565787,764626243⟩ := move_good p1915 68

set_option maxRecDepth 30000 in
private theorem p1946 : Good weight ⟨68,41,145505960,769098256⟩ := move_good p1916 68

set_option maxRecDepth 30000 in
private theorem p1947 : Good weight ⟨68,42,157350764,773375863⟩ := move_good p1917 68

set_option maxRecDepth 30000 in
private theorem p1948 : Good weight ⟨68,43,166415116,777108134⟩ := move_good p1918 68

set_option maxRecDepth 30000 in
private theorem p1949 : Good weight ⟨68,44,179612664,780348952⟩ := move_good p1919 68

set_option maxRecDepth 30000 in
private theorem p1950 : Good weight ⟨68,45,192342910,783290251⟩ := move_good p1920 68

set_option maxRecDepth 30000 in
private theorem p1951 : Good weight ⟨68,46,207997910,785821806⟩ := move_good p1921 68

set_option maxRecDepth 30000 in
private theorem p1952 : Good weight ⟨68,47,222267165,787987996⟩ := move_good p1922 68

set_option maxRecDepth 30000 in
private theorem p1953 : Good weight ⟨68,48,238470980,767066521⟩ := move_good p1923 68

set_option maxRecDepth 30000 in
private theorem p1954 : Good weight ⟨68,49,257745104,771444864⟩ := move_good p1924 68

set_option maxRecDepth 30000 in
private theorem p1955 : Good weight ⟨68,50,276826294,775722471⟩ := move_good p1925 68

set_option maxRecDepth 30000 in
private theorem p1956 : Good weight ⟨68,51,301457651,779454742⟩ := move_good p1926 68

set_option maxRecDepth 30000 in
private theorem p1957 : Good weight ⟨68,23,12450433,652440286⟩ := join_good p1899 p1928

set_option maxRecDepth 30000 in
private theorem p1958 : Good weight ⟨68,24,15391732,668095286⟩ := join_good p1900 p1929

set_option maxRecDepth 30000 in
private theorem p1959 : Good weight ⟨68,25,18632550,680825532⟩ := join_good p1901 p1930

set_option maxRecDepth 30000 in
private theorem p1960 : Good weight ⟨68,26,22364821,694023080⟩ := join_good p1902 p1931

set_option maxRecDepth 30000 in
private theorem p1961 : Good weight ⟨68,27,26642428,703087432⟩ := join_good p1903 p1932

set_option maxRecDepth 30000 in
private theorem p1962 : Good weight ⟨68,28,31114441,714932236⟩ := join_good p1904 p1933

set_option maxRecDepth 30000 in
private theorem p1963 : Good weight ⟨68,29,36659705,723872409⟩ := join_good p1905 p1934

set_option maxRecDepth 30000 in
private theorem p1964 : Good weight ⟨68,30,42440905,731349257⟩ := join_good p1906 p1935

set_option maxRecDepth 30000 in
private theorem p1965 : Good weight ⟨68,31,48716482,739401596⟩ := join_good p1907 p1936

set_option maxRecDepth 30000 in
private theorem p1966 : Good weight ⟨68,32,28746962,746049367⟩ := join_good p1908 p1937

set_option maxRecDepth 30000 in
private theorem p1967 : Good weight ⟨68,33,32780888,751450226⟩ := join_good p1909 p1938

set_option maxRecDepth 30000 in
private theorem p1968 : Good weight ⟨68,34,37857618,757883066⟩ := join_good p1910 p1939

set_option maxRecDepth 30000 in
private theorem p1969 : Good weight ⟨68,35,44290458,762959796⟩ := join_good p1911 p1940

set_option maxRecDepth 30000 in
private theorem p1970 : Good weight ⟨68,36,49691317,766993722⟩ := join_good p1912 p1941

set_option maxRecDepth 30000 in
private theorem p1971 : Good weight ⟨68,37,56339088,747024202⟩ := join_good p1913 p1942

set_option maxRecDepth 30000 in
private theorem p1972 : Good weight ⟨68,38,64391427,753299779⟩ := join_good p1914 p1943

set_option maxRecDepth 30000 in
private theorem p1973 : Good weight ⟨68,39,71868275,759080979⟩ := join_good p1915 p1944

set_option maxRecDepth 30000 in
private theorem p1974 : Good weight ⟨68,40,80808448,764626243⟩ := join_good p1916 p1945

set_option maxRecDepth 30000 in
private theorem p1975 : Good weight ⟨68,41,92653252,769098256⟩ := join_good p1917 p1946

set_option maxRecDepth 30000 in
private theorem p1976 : Good weight ⟨68,42,101717604,773375863⟩ := join_good p1918 p1947

set_option maxRecDepth 30000 in
private theorem p1977 : Good weight ⟨68,43,114915152,777108134⟩ := join_good p1919 p1948

set_option maxRecDepth 30000 in
private theorem p1978 : Good weight ⟨68,44,127645398,780348952⟩ := join_good p1920 p1949

set_option maxRecDepth 30000 in
private theorem p1979 : Good weight ⟨68,45,143300398,783290251⟩ := join_good p1921 p1950

set_option maxRecDepth 30000 in
private theorem p1980 : Good weight ⟨68,46,157569653,785821806⟩ := join_good p1922 p1951

set_option maxRecDepth 30000 in
private theorem p1981 : Good weight ⟨68,47,173773468,787987996⟩ := join_good p1923 p1952

set_option maxRecDepth 30000 in
private theorem p1982 : Good weight ⟨68,48,193047592,767066521⟩ := join_good p1924 p1953

set_option maxRecDepth 30000 in
private theorem p1983 : Good weight ⟨68,49,212128782,771444864⟩ := join_good p1925 p1954

set_option maxRecDepth 30000 in
private theorem p1984 : Good weight ⟨68,50,236760139,775722471⟩ := join_good p1926 p1955

set_option maxRecDepth 30000 in
private theorem p1985 : Good weight ⟨68,51,260055827,779454742⟩ := join_good p1927 p1956

set_option maxRecDepth 30000 in
private theorem p1986 : Good weight ⟨69,24,81660067,721649920⟩ := move_good p1957 69

set_option maxRecDepth 30000 in
private theorem p1987 : Good weight ⟨69,25,84601366,737304920⟩ := move_good p1958 69

set_option maxRecDepth 30000 in
private theorem p1988 : Good weight ⟨69,26,87842184,750035166⟩ := move_good p1959 69

set_option maxRecDepth 30000 in
private theorem p1989 : Good weight ⟨69,27,91574455,763232714⟩ := move_good p1960 69

set_option maxRecDepth 30000 in
private theorem p1990 : Good weight ⟨69,28,95852062,772297066⟩ := move_good p1961 69

set_option maxRecDepth 30000 in
private theorem p1991 : Good weight ⟨69,29,100324075,784141870⟩ := move_good p1962 69

set_option maxRecDepth 30000 in
private theorem p1992 : Good weight ⟨69,30,105869339,793082043⟩ := move_good p1963 69

set_option maxRecDepth 30000 in
private theorem p1993 : Good weight ⟨69,31,111650539,800558891⟩ := move_good p1964 69

set_option maxRecDepth 30000 in
private theorem p1994 : Good weight ⟨69,32,117926116,808611230⟩ := move_good p1965 69

set_option maxRecDepth 30000 in
private theorem p1995 : Good weight ⟨69,33,97956596,815259001⟩ := move_good p1966 69

set_option maxRecDepth 30000 in
private theorem p1996 : Good weight ⟨69,34,101990522,820659860⟩ := move_good p1967 69

set_option maxRecDepth 30000 in
private theorem p1997 : Good weight ⟨69,35,107067252,827092700⟩ := move_good p1968 69

set_option maxRecDepth 30000 in
private theorem p1998 : Good weight ⟨69,36,113500092,832169430⟩ := move_good p1969 69

set_option maxRecDepth 30000 in
private theorem p1999 : Good weight ⟨69,37,118900951,836203356⟩ := move_good p1970 69

set_option maxRecDepth 30000 in
private theorem p2000 : Good weight ⟨69,38,125548722,816233836⟩ := move_good p1971 69

set_option maxRecDepth 30000 in
private theorem p2001 : Good weight ⟨69,39,133601061,822509413⟩ := move_good p1972 69

set_option maxRecDepth 30000 in
private theorem p2002 : Good weight ⟨69,40,141077909,828290613⟩ := move_good p1973 69

set_option maxRecDepth 30000 in
private theorem p2003 : Good weight ⟨69,41,150018082,833835877⟩ := move_good p1974 69

set_option maxRecDepth 30000 in
private theorem p2004 : Good weight ⟨69,42,161862886,838307890⟩ := move_good p1975 69

set_option maxRecDepth 30000 in
private theorem p2005 : Good weight ⟨69,43,170927238,842585497⟩ := move_good p1976 69

set_option maxRecDepth 30000 in
private theorem p2006 : Good weight ⟨69,44,184124786,846317768⟩ := move_good p1977 69

set_option maxRecDepth 30000 in
private theorem p2007 : Good weight ⟨69,45,196855032,849558586⟩ := move_good p1978 69

set_option maxRecDepth 30000 in
private theorem p2008 : Good weight ⟨69,46,212510032,852499885⟩ := move_good p1979 69

set_option maxRecDepth 30000 in
private theorem p2009 : Good weight ⟨69,47,226779287,855031440⟩ := move_good p1980 69

set_option maxRecDepth 30000 in
private theorem p2010 : Good weight ⟨69,48,242983102,857197630⟩ := move_good p1981 69

set_option maxRecDepth 30000 in
private theorem p2011 : Good weight ⟨69,49,262257226,836276155⟩ := move_good p1982 69

set_option maxRecDepth 30000 in
private theorem p2012 : Good weight ⟨69,50,281338416,840654498⟩ := move_good p1983 69

set_option maxRecDepth 30000 in
private theorem p2013 : Good weight ⟨69,51,305969773,844932105⟩ := move_good p1984 69

set_option maxRecDepth 30000 in
private theorem p2014 : Good weight ⟨69,24,15391732,721649920⟩ := join_good p1958 p1986

set_option maxRecDepth 30000 in
private theorem p2015 : Good weight ⟨69,25,18632550,737304920⟩ := join_good p1959 p1987

set_option maxRecDepth 30000 in
private theorem p2016 : Good weight ⟨69,26,22364821,750035166⟩ := join_good p1960 p1988

set_option maxRecDepth 30000 in
private theorem p2017 : Good weight ⟨69,27,26642428,763232714⟩ := join_good p1961 p1989

set_option maxRecDepth 30000 in
private theorem p2018 : Good weight ⟨69,28,31114441,772297066⟩ := join_good p1962 p1990

set_option maxRecDepth 30000 in
private theorem p2019 : Good weight ⟨69,29,36659705,784141870⟩ := join_good p1963 p1991

set_option maxRecDepth 30000 in
private theorem p2020 : Good weight ⟨69,30,42440905,793082043⟩ := join_good p1964 p1992

set_option maxRecDepth 30000 in
private theorem p2021 : Good weight ⟨69,31,48716482,800558891⟩ := join_good p1965 p1993

set_option maxRecDepth 30000 in
private theorem p2022 : Good weight ⟨69,32,28746962,808611230⟩ := join_good p1966 p1994

set_option maxRecDepth 30000 in
private theorem p2023 : Good weight ⟨69,33,32780888,815259001⟩ := join_good p1967 p1995

set_option maxRecDepth 30000 in
private theorem p2024 : Good weight ⟨69,34,37857618,820659860⟩ := join_good p1968 p1996

set_option maxRecDepth 30000 in
private theorem p2025 : Good weight ⟨69,35,44290458,827092700⟩ := join_good p1969 p1997

set_option maxRecDepth 30000 in
private theorem p2026 : Good weight ⟨69,36,49691317,832169430⟩ := join_good p1970 p1998

set_option maxRecDepth 30000 in
private theorem p2027 : Good weight ⟨69,37,56339088,836203356⟩ := join_good p1971 p1999

set_option maxRecDepth 30000 in
private theorem p2028 : Good weight ⟨69,38,64391427,816233836⟩ := join_good p1972 p2000

set_option maxRecDepth 30000 in
private theorem p2029 : Good weight ⟨69,39,71868275,822509413⟩ := join_good p1973 p2001

set_option maxRecDepth 30000 in
private theorem p2030 : Good weight ⟨69,40,80808448,828290613⟩ := join_good p1974 p2002

set_option maxRecDepth 30000 in
private theorem p2031 : Good weight ⟨69,41,92653252,833835877⟩ := join_good p1975 p2003

set_option maxRecDepth 30000 in
private theorem p2032 : Good weight ⟨69,42,101717604,838307890⟩ := join_good p1976 p2004

set_option maxRecDepth 30000 in
private theorem p2033 : Good weight ⟨69,43,114915152,842585497⟩ := join_good p1977 p2005

set_option maxRecDepth 30000 in
private theorem p2034 : Good weight ⟨69,44,127645398,846317768⟩ := join_good p1978 p2006

set_option maxRecDepth 30000 in
private theorem p2035 : Good weight ⟨69,45,143300398,849558586⟩ := join_good p1979 p2007

set_option maxRecDepth 30000 in
private theorem p2036 : Good weight ⟨69,46,157569653,852499885⟩ := join_good p1980 p2008

set_option maxRecDepth 30000 in
private theorem p2037 : Good weight ⟨69,47,173773468,855031440⟩ := join_good p1981 p2009

set_option maxRecDepth 30000 in
private theorem p2038 : Good weight ⟨69,48,193047592,857197630⟩ := join_good p1982 p2010

set_option maxRecDepth 30000 in
private theorem p2039 : Good weight ⟨69,49,212128782,836276155⟩ := join_good p1983 p2011

set_option maxRecDepth 30000 in
private theorem p2040 : Good weight ⟨69,50,236760139,840654498⟩ := join_good p1984 p2012

set_option maxRecDepth 30000 in
private theorem p2041 : Good weight ⟨69,51,260055827,844932105⟩ := join_good p1985 p2013

set_option maxRecDepth 30000 in
private theorem p2042 : Good weight ⟨70,25,90979760,797237948⟩ := move_good p2014 70

set_option maxRecDepth 30000 in
private theorem p2043 : Good weight ⟨70,26,94220578,812892948⟩ := move_good p2015 70

set_option maxRecDepth 30000 in
private theorem p2044 : Good weight ⟨70,27,97952849,825623194⟩ := move_good p2016 70

set_option maxRecDepth 30000 in
private theorem p2045 : Good weight ⟨70,28,102230456,838820742⟩ := move_good p2017 70

set_option maxRecDepth 30000 in
private theorem p2046 : Good weight ⟨70,29,106702469,847885094⟩ := move_good p2018 70

set_option maxRecDepth 30000 in
private theorem p2047 : Good weight ⟨70,30,112247733,859729898⟩ := move_good p2019 70

set_option maxRecDepth 30000 in
private theorem p2048 : Good weight ⟨70,31,118028933,868670071⟩ := move_good p2020 70

set_option maxRecDepth 30000 in
private theorem p2049 : Good weight ⟨70,32,124304510,876146919⟩ := move_good p2021 70

set_option maxRecDepth 30000 in
private theorem p2050 : Good weight ⟨70,33,104334990,884199258⟩ := move_good p2022 70

set_option maxRecDepth 30000 in
private theorem p2051 : Good weight ⟨70,34,108368916,890847029⟩ := move_good p2023 70

set_option maxRecDepth 30000 in
private theorem p2052 : Good weight ⟨70,35,113445646,896247888⟩ := move_good p2024 70

set_option maxRecDepth 30000 in
private theorem p2053 : Good weight ⟨70,36,119878486,902680728⟩ := move_good p2025 70

set_option maxRecDepth 30000 in
private theorem p2054 : Good weight ⟨70,37,125279345,907757458⟩ := move_good p2026 70

set_option maxRecDepth 30000 in
private theorem p2055 : Good weight ⟨70,38,131927116,911791384⟩ := move_good p2027 70

set_option maxRecDepth 30000 in
private theorem p2056 : Good weight ⟨70,39,139979455,891821864⟩ := move_good p2028 70

set_option maxRecDepth 30000 in
private theorem p2057 : Good weight ⟨70,40,147456303,898097441⟩ := move_good p2029 70

set_option maxRecDepth 30000 in
private theorem p2058 : Good weight ⟨70,41,156396476,903878641⟩ := move_good p2030 70

set_option maxRecDepth 30000 in
private theorem p2059 : Good weight ⟨70,42,168241280,909423905⟩ := move_good p2031 70

set_option maxRecDepth 30000 in
private theorem p2060 : Good weight ⟨70,43,177305632,913895918⟩ := move_good p2032 70

set_option maxRecDepth 30000 in
private theorem p2061 : Good weight ⟨70,44,190503180,918173525⟩ := move_good p2033 70

set_option maxRecDepth 30000 in
private theorem p2062 : Good weight ⟨70,45,203233426,921905796⟩ := move_good p2034 70

set_option maxRecDepth 30000 in
private theorem p2063 : Good weight ⟨70,46,218888426,925146614⟩ := move_good p2035 70

set_option maxRecDepth 30000 in
private theorem p2064 : Good weight ⟨70,47,233157681,928087913⟩ := move_good p2036 70

set_option maxRecDepth 30000 in
private theorem p2065 : Good weight ⟨70,48,249361496,930619468⟩ := move_good p2037 70

set_option maxRecDepth 30000 in
private theorem p2066 : Good weight ⟨70,49,268635620,932785658⟩ := move_good p2038 70

set_option maxRecDepth 30000 in
private theorem p2067 : Good weight ⟨70,50,287716810,911864183⟩ := move_good p2039 70

set_option maxRecDepth 30000 in
private theorem p2068 : Good weight ⟨70,51,312348167,916242526⟩ := move_good p2040 70

set_option maxRecDepth 30000 in
private theorem p2069 : Good weight ⟨70,25,18632550,797237948⟩ := join_good p2015 p2042

set_option maxRecDepth 30000 in
private theorem p2070 : Good weight ⟨70,26,22364821,812892948⟩ := join_good p2016 p2043

set_option maxRecDepth 30000 in
private theorem p2071 : Good weight ⟨70,27,26642428,825623194⟩ := join_good p2017 p2044

set_option maxRecDepth 30000 in
private theorem p2072 : Good weight ⟨70,28,31114441,838820742⟩ := join_good p2018 p2045

set_option maxRecDepth 30000 in
private theorem p2073 : Good weight ⟨70,29,36659705,847885094⟩ := join_good p2019 p2046

set_option maxRecDepth 30000 in
private theorem p2074 : Good weight ⟨70,30,42440905,859729898⟩ := join_good p2020 p2047

set_option maxRecDepth 30000 in
private theorem p2075 : Good weight ⟨70,31,48716482,868670071⟩ := join_good p2021 p2048

set_option maxRecDepth 30000 in
private theorem p2076 : Good weight ⟨70,32,28746962,876146919⟩ := join_good p2022 p2049

set_option maxRecDepth 30000 in
private theorem p2077 : Good weight ⟨70,33,32780888,884199258⟩ := join_good p2023 p2050

set_option maxRecDepth 30000 in
private theorem p2078 : Good weight ⟨70,34,37857618,890847029⟩ := join_good p2024 p2051

set_option maxRecDepth 30000 in
private theorem p2079 : Good weight ⟨70,35,44290458,896247888⟩ := join_good p2025 p2052

set_option maxRecDepth 30000 in
private theorem p2080 : Good weight ⟨70,36,49691317,902680728⟩ := join_good p2026 p2053

set_option maxRecDepth 30000 in
private theorem p2081 : Good weight ⟨70,37,56339088,907757458⟩ := join_good p2027 p2054

set_option maxRecDepth 30000 in
private theorem p2082 : Good weight ⟨70,38,64391427,911791384⟩ := join_good p2028 p2055

set_option maxRecDepth 30000 in
private theorem p2083 : Good weight ⟨70,39,71868275,891821864⟩ := join_good p2029 p2056

set_option maxRecDepth 30000 in
private theorem p2084 : Good weight ⟨70,40,80808448,898097441⟩ := join_good p2030 p2057

set_option maxRecDepth 30000 in
private theorem p2085 : Good weight ⟨70,41,92653252,903878641⟩ := join_good p2031 p2058

set_option maxRecDepth 30000 in
private theorem p2086 : Good weight ⟨70,42,101717604,909423905⟩ := join_good p2032 p2059

set_option maxRecDepth 30000 in
private theorem p2087 : Good weight ⟨70,43,114915152,913895918⟩ := join_good p2033 p2060

set_option maxRecDepth 30000 in
private theorem p2088 : Good weight ⟨70,44,127645398,918173525⟩ := join_good p2034 p2061

set_option maxRecDepth 30000 in
private theorem p2089 : Good weight ⟨70,45,143300398,921905796⟩ := join_good p2035 p2062

set_option maxRecDepth 30000 in
private theorem p2090 : Good weight ⟨70,46,157569653,925146614⟩ := join_good p2036 p2063

set_option maxRecDepth 30000 in
private theorem p2091 : Good weight ⟨70,47,173773468,928087913⟩ := join_good p2037 p2064

set_option maxRecDepth 30000 in
private theorem p2092 : Good weight ⟨70,48,193047592,930619468⟩ := join_good p2038 p2065

set_option maxRecDepth 30000 in
private theorem p2093 : Good weight ⟨70,49,212128782,932785658⟩ := join_good p2039 p2066

set_option maxRecDepth 30000 in
private theorem p2094 : Good weight ⟨70,50,236760139,911864183⟩ := join_good p2040 p2067

set_option maxRecDepth 30000 in
private theorem p2095 : Good weight ⟨70,51,260055827,916242526⟩ := join_good p2041 p2068

set_option maxRecDepth 30000 in
private theorem p2096 : Good weight ⟨71,26,99286211,877891609⟩ := move_good p2069 71

set_option maxRecDepth 30000 in
private theorem p2097 : Good weight ⟨71,27,103018482,893546609⟩ := move_good p2070 71

set_option maxRecDepth 30000 in
private theorem p2098 : Good weight ⟨71,28,107296089,906276855⟩ := move_good p2071 71

set_option maxRecDepth 30000 in
private theorem p2099 : Good weight ⟨71,29,111768102,919474403⟩ := move_good p2072 71

set_option maxRecDepth 30000 in
private theorem p2100 : Good weight ⟨71,30,117313366,928538755⟩ := move_good p2073 71

set_option maxRecDepth 30000 in
private theorem p2101 : Good weight ⟨71,31,123094566,940383559⟩ := move_good p2074 71

set_option maxRecDepth 30000 in
private theorem p2102 : Good weight ⟨71,32,129370143,949323732⟩ := move_good p2075 71

set_option maxRecDepth 30000 in
private theorem p2103 : Good weight ⟨71,33,109400623,956800580⟩ := move_good p2076 71

set_option maxRecDepth 30000 in
private theorem p2104 : Good weight ⟨71,34,113434549,964852919⟩ := move_good p2077 71

set_option maxRecDepth 30000 in
private theorem p2105 : Good weight ⟨71,35,118511279,971500690⟩ := move_good p2078 71

set_option maxRecDepth 30000 in
private theorem p2106 : Good weight ⟨71,36,124944119,976901549⟩ := move_good p2079 71

set_option maxRecDepth 30000 in
private theorem p2107 : Good weight ⟨71,37,130344978,983334389⟩ := move_good p2080 71

set_option maxRecDepth 30000 in
private theorem p2108 : Good weight ⟨71,38,136992749,988411119⟩ := move_good p2081 71

set_option maxRecDepth 30000 in
private theorem p2109 : Good weight ⟨71,39,145045088,992445045⟩ := move_good p2082 71

set_option maxRecDepth 30000 in
private theorem p2110 : Good weight ⟨71,40,152521936,972475525⟩ := move_good p2083 71

set_option maxRecDepth 30000 in
private theorem p2111 : Good weight ⟨71,41,161462109,978751102⟩ := move_good p2084 71

set_option maxRecDepth 30000 in
private theorem p2112 : Good weight ⟨71,42,173306913,984532302⟩ := move_good p2085 71

set_option maxRecDepth 30000 in
private theorem p2113 : Good weight ⟨71,43,182371265,990077566⟩ := move_good p2086 71

set_option maxRecDepth 30000 in
private theorem p2114 : Good weight ⟨71,44,195568813,994549579⟩ := move_good p2087 71

set_option maxRecDepth 30000 in
private theorem p2115 : Good weight ⟨71,45,208299059,998827186⟩ := move_good p2088 71

set_option maxRecDepth 30000 in
private theorem p2116 : Good weight ⟨71,46,223954059,1002559457⟩ := move_good p2089 71

set_option maxRecDepth 30000 in
private theorem p2117 : Good weight ⟨71,47,238223314,1005800275⟩ := move_good p2090 71

set_option maxRecDepth 30000 in
private theorem p2118 : Good weight ⟨71,48,254427129,1008741574⟩ := move_good p2091 71

set_option maxRecDepth 30000 in
private theorem p2119 : Good weight ⟨71,49,273701253,1011273129⟩ := move_good p2092 71

set_option maxRecDepth 30000 in
private theorem p2120 : Good weight ⟨71,50,292782443,1013439319⟩ := move_good p2093 71

set_option maxRecDepth 30000 in
private theorem p2121 : Good weight ⟨71,51,317413800,992517844⟩ := move_good p2094 71

set_option maxRecDepth 30000 in
private theorem p2122 : Good weight ⟨71,26,22364821,877891609⟩ := join_good p2070 p2096

set_option maxRecDepth 30000 in
private theorem p2123 : Good weight ⟨71,27,26642428,893546609⟩ := join_good p2071 p2097

set_option maxRecDepth 30000 in
private theorem p2124 : Good weight ⟨71,28,31114441,906276855⟩ := join_good p2072 p2098

set_option maxRecDepth 30000 in
private theorem p2125 : Good weight ⟨71,29,36659705,919474403⟩ := join_good p2073 p2099

set_option maxRecDepth 30000 in
private theorem p2126 : Good weight ⟨71,30,42440905,928538755⟩ := join_good p2074 p2100

set_option maxRecDepth 30000 in
private theorem p2127 : Good weight ⟨71,31,48716482,940383559⟩ := join_good p2075 p2101

set_option maxRecDepth 30000 in
private theorem p2128 : Good weight ⟨71,32,28746962,949323732⟩ := join_good p2076 p2102

set_option maxRecDepth 30000 in
private theorem p2129 : Good weight ⟨71,33,32780888,956800580⟩ := join_good p2077 p2103

set_option maxRecDepth 30000 in
private theorem p2130 : Good weight ⟨71,34,37857618,964852919⟩ := join_good p2078 p2104

set_option maxRecDepth 30000 in
private theorem p2131 : Good weight ⟨71,35,44290458,971500690⟩ := join_good p2079 p2105

set_option maxRecDepth 30000 in
private theorem p2132 : Good weight ⟨71,36,49691317,976901549⟩ := join_good p2080 p2106

set_option maxRecDepth 30000 in
private theorem p2133 : Good weight ⟨71,37,56339088,983334389⟩ := join_good p2081 p2107

set_option maxRecDepth 30000 in
private theorem p2134 : Good weight ⟨71,38,64391427,988411119⟩ := join_good p2082 p2108

set_option maxRecDepth 30000 in
private theorem p2135 : Good weight ⟨71,39,71868275,992445045⟩ := join_good p2083 p2109

set_option maxRecDepth 30000 in
private theorem p2136 : Good weight ⟨71,40,80808448,972475525⟩ := join_good p2084 p2110

set_option maxRecDepth 30000 in
private theorem p2137 : Good weight ⟨71,41,92653252,978751102⟩ := join_good p2085 p2111

set_option maxRecDepth 30000 in
private theorem p2138 : Good weight ⟨71,42,101717604,984532302⟩ := join_good p2086 p2112

set_option maxRecDepth 30000 in
private theorem p2139 : Good weight ⟨71,43,114915152,990077566⟩ := join_good p2087 p2113

set_option maxRecDepth 30000 in
private theorem p2140 : Good weight ⟨71,44,127645398,994549579⟩ := join_good p2088 p2114

set_option maxRecDepth 30000 in
private theorem p2141 : Good weight ⟨71,45,143300398,998827186⟩ := join_good p2089 p2115

set_option maxRecDepth 30000 in
private theorem p2142 : Good weight ⟨71,46,157569653,1002559457⟩ := join_good p2090 p2116

set_option maxRecDepth 30000 in
private theorem p2143 : Good weight ⟨71,47,173773468,1005800275⟩ := join_good p2091 p2117

set_option maxRecDepth 30000 in
private theorem p2144 : Good weight ⟨71,48,193047592,1008741574⟩ := join_good p2092 p2118

set_option maxRecDepth 30000 in
private theorem p2145 : Good weight ⟨71,49,212128782,1011273129⟩ := join_good p2093 p2119

set_option maxRecDepth 30000 in
private theorem p2146 : Good weight ⟨71,50,236760139,1013439319⟩ := join_good p2094 p2120

set_option maxRecDepth 30000 in
private theorem p2147 : Good weight ⟨71,51,260055827,992517844⟩ := join_good p2095 p2121

set_option maxRecDepth 30000 in
private theorem p2148 : Good weight ⟨72,27,108334558,963861346⟩ := move_good p2122 72

set_option maxRecDepth 30000 in
private theorem p2149 : Good weight ⟨72,28,112612165,979516346⟩ := move_good p2123 72

set_option maxRecDepth 30000 in
private theorem p2150 : Good weight ⟨72,29,117084178,992246592⟩ := move_good p2124 72

set_option maxRecDepth 30000 in
private theorem p2151 : Good weight ⟨72,30,122629442,1005444140⟩ := move_good p2125 72

set_option maxRecDepth 30000 in
private theorem p2152 : Good weight ⟨72,31,128410642,1014508492⟩ := move_good p2126 72

set_option maxRecDepth 30000 in
private theorem p2153 : Good weight ⟨72,32,134686219,1026353296⟩ := move_good p2127 72

set_option maxRecDepth 30000 in
private theorem p2154 : Good weight ⟨72,33,114716699,1035293469⟩ := move_good p2128 72

set_option maxRecDepth 30000 in
private theorem p2155 : Good weight ⟨72,34,118750625,1042770317⟩ := move_good p2129 72

set_option maxRecDepth 30000 in
private theorem p2156 : Good weight ⟨72,35,123827355,1050822656⟩ := move_good p2130 72

set_option maxRecDepth 30000 in
private theorem p2157 : Good weight ⟨72,36,130260195,1057470427⟩ := move_good p2131 72

set_option maxRecDepth 30000 in
private theorem p2158 : Good weight ⟨72,37,135661054,1062871286⟩ := move_good p2132 72

set_option maxRecDepth 30000 in
private theorem p2159 : Good weight ⟨72,38,142308825,1069304126⟩ := move_good p2133 72

set_option maxRecDepth 30000 in
private theorem p2160 : Good weight ⟨72,39,150361164,1074380856⟩ := move_good p2134 72

set_option maxRecDepth 30000 in
private theorem p2161 : Good weight ⟨72,40,157838012,1078414782⟩ := move_good p2135 72

set_option maxRecDepth 30000 in
private theorem p2162 : Good weight ⟨72,41,166778185,1058445262⟩ := move_good p2136 72

set_option maxRecDepth 30000 in
private theorem p2163 : Good weight ⟨72,42,178622989,1064720839⟩ := move_good p2137 72

set_option maxRecDepth 30000 in
private theorem p2164 : Good weight ⟨72,43,187687341,1070502039⟩ := move_good p2138 72

set_option maxRecDepth 30000 in
private theorem p2165 : Good weight ⟨72,44,200884889,1076047303⟩ := move_good p2139 72

set_option maxRecDepth 30000 in
private theorem p2166 : Good weight ⟨72,45,213615135,1080519316⟩ := move_good p2140 72

set_option maxRecDepth 30000 in
private theorem p2167 : Good weight ⟨72,46,229270135,1084796923⟩ := move_good p2141 72

set_option maxRecDepth 30000 in
private theorem p2168 : Good weight ⟨72,47,243539390,1088529194⟩ := move_good p2142 72

set_option maxRecDepth 30000 in
private theorem p2169 : Good weight ⟨72,48,259743205,1091770012⟩ := move_good p2143 72

set_option maxRecDepth 30000 in
private theorem p2170 : Good weight ⟨72,49,279017329,1094711311⟩ := move_good p2144 72

set_option maxRecDepth 30000 in
private theorem p2171 : Good weight ⟨72,50,298098519,1097242866⟩ := move_good p2145 72

set_option maxRecDepth 30000 in
private theorem p2172 : Good weight ⟨72,51,322729876,1099409056⟩ := move_good p2146 72

set_option maxRecDepth 30000 in
private theorem p2173 : Good weight ⟨72,27,26642428,963861346⟩ := join_good p2123 p2148

set_option maxRecDepth 30000 in
private theorem p2174 : Good weight ⟨72,28,31114441,979516346⟩ := join_good p2124 p2149

set_option maxRecDepth 30000 in
private theorem p2175 : Good weight ⟨72,29,36659705,992246592⟩ := join_good p2125 p2150

set_option maxRecDepth 30000 in
private theorem p2176 : Good weight ⟨72,30,42440905,1005444140⟩ := join_good p2126 p2151

set_option maxRecDepth 30000 in
private theorem p2177 : Good weight ⟨72,31,48716482,1014508492⟩ := join_good p2127 p2152

set_option maxRecDepth 30000 in
private theorem p2178 : Good weight ⟨72,32,28746962,1026353296⟩ := join_good p2128 p2153

set_option maxRecDepth 30000 in
private theorem p2179 : Good weight ⟨72,33,32780888,1035293469⟩ := join_good p2129 p2154

set_option maxRecDepth 30000 in
private theorem p2180 : Good weight ⟨72,34,37857618,1042770317⟩ := join_good p2130 p2155

set_option maxRecDepth 30000 in
private theorem p2181 : Good weight ⟨72,35,44290458,1050822656⟩ := join_good p2131 p2156

set_option maxRecDepth 30000 in
private theorem p2182 : Good weight ⟨72,36,49691317,1057470427⟩ := join_good p2132 p2157

set_option maxRecDepth 30000 in
private theorem p2183 : Good weight ⟨72,37,56339088,1062871286⟩ := join_good p2133 p2158

set_option maxRecDepth 30000 in
private theorem p2184 : Good weight ⟨72,38,64391427,1069304126⟩ := join_good p2134 p2159

set_option maxRecDepth 30000 in
private theorem p2185 : Good weight ⟨72,39,71868275,1074380856⟩ := join_good p2135 p2160

set_option maxRecDepth 30000 in
private theorem p2186 : Good weight ⟨72,40,80808448,1078414782⟩ := join_good p2136 p2161

set_option maxRecDepth 30000 in
private theorem p2187 : Good weight ⟨72,41,92653252,1058445262⟩ := join_good p2137 p2162

set_option maxRecDepth 30000 in
private theorem p2188 : Good weight ⟨72,42,101717604,1064720839⟩ := join_good p2138 p2163

set_option maxRecDepth 30000 in
private theorem p2189 : Good weight ⟨72,43,114915152,1070502039⟩ := join_good p2139 p2164

set_option maxRecDepth 30000 in
private theorem p2190 : Good weight ⟨72,44,127645398,1076047303⟩ := join_good p2140 p2165

set_option maxRecDepth 30000 in
private theorem p2191 : Good weight ⟨72,45,143300398,1080519316⟩ := join_good p2141 p2166

set_option maxRecDepth 30000 in
private theorem p2192 : Good weight ⟨72,46,157569653,1084796923⟩ := join_good p2142 p2167

set_option maxRecDepth 30000 in
private theorem p2193 : Good weight ⟨72,47,173773468,1088529194⟩ := join_good p2143 p2168

set_option maxRecDepth 30000 in
private theorem p2194 : Good weight ⟨72,48,193047592,1091770012⟩ := join_good p2144 p2169

set_option maxRecDepth 30000 in
private theorem p2195 : Good weight ⟨72,49,212128782,1094711311⟩ := join_good p2145 p2170

set_option maxRecDepth 30000 in
private theorem p2196 : Good weight ⟨72,50,236760139,1097242866⟩ := join_good p2146 p2171

set_option maxRecDepth 30000 in
private theorem p2197 : Good weight ⟨72,51,260055827,1099409056⟩ := join_good p2147 p2172

set_option maxRecDepth 30000 in
private theorem p2198 : Good weight ⟨73,28,116299356,1053518274⟩ := move_good p2173 73

set_option maxRecDepth 30000 in
private theorem p2199 : Good weight ⟨73,29,120771369,1069173274⟩ := move_good p2174 73

set_option maxRecDepth 30000 in
private theorem p2200 : Good weight ⟨73,30,126316633,1081903520⟩ := move_good p2175 73

set_option maxRecDepth 30000 in
private theorem p2201 : Good weight ⟨73,31,132097833,1095101068⟩ := move_good p2176 73

set_option maxRecDepth 30000 in
private theorem p2202 : Good weight ⟨73,32,138373410,1104165420⟩ := move_good p2177 73

set_option maxRecDepth 30000 in
private theorem p2203 : Good weight ⟨73,33,118403890,1116010224⟩ := move_good p2178 73

set_option maxRecDepth 30000 in
private theorem p2204 : Good weight ⟨73,34,122437816,1124950397⟩ := move_good p2179 73

set_option maxRecDepth 30000 in
private theorem p2205 : Good weight ⟨73,35,127514546,1132427245⟩ := move_good p2180 73

set_option maxRecDepth 30000 in
private theorem p2206 : Good weight ⟨73,36,133947386,1140479584⟩ := move_good p2181 73

set_option maxRecDepth 30000 in
private theorem p2207 : Good weight ⟨73,37,139348245,1147127355⟩ := move_good p2182 73

set_option maxRecDepth 30000 in
private theorem p2208 : Good weight ⟨73,38,145996016,1152528214⟩ := move_good p2183 73

set_option maxRecDepth 30000 in
private theorem p2209 : Good weight ⟨73,39,154048355,1158961054⟩ := move_good p2184 73

set_option maxRecDepth 30000 in
private theorem p2210 : Good weight ⟨73,40,161525203,1164037784⟩ := move_good p2185 73

set_option maxRecDepth 30000 in
private theorem p2211 : Good weight ⟨73,41,170465376,1168071710⟩ := move_good p2186 73

set_option maxRecDepth 30000 in
private theorem p2212 : Good weight ⟨73,42,182310180,1148102190⟩ := move_good p2187 73

set_option maxRecDepth 30000 in
private theorem p2213 : Good weight ⟨73,43,191374532,1154377767⟩ := move_good p2188 73

set_option maxRecDepth 30000 in
private theorem p2214 : Good weight ⟨73,44,204572080,1160158967⟩ := move_good p2189 73

set_option maxRecDepth 30000 in
private theorem p2215 : Good weight ⟨73,45,217302326,1165704231⟩ := move_good p2190 73

set_option maxRecDepth 30000 in
private theorem p2216 : Good weight ⟨73,46,232957326,1170176244⟩ := move_good p2191 73

set_option maxRecDepth 30000 in
private theorem p2217 : Good weight ⟨73,47,247226581,1174453851⟩ := move_good p2192 73

set_option maxRecDepth 30000 in
private theorem p2218 : Good weight ⟨73,48,263430396,1178186122⟩ := move_good p2193 73

set_option maxRecDepth 30000 in
private theorem p2219 : Good weight ⟨73,49,282704520,1181426940⟩ := move_good p2194 73

set_option maxRecDepth 30000 in
private theorem p2220 : Good weight ⟨73,50,301785710,1184368239⟩ := move_good p2195 73

set_option maxRecDepth 30000 in
private theorem p2221 : Good weight ⟨73,51,326417067,1186899794⟩ := move_good p2196 73

set_option maxRecDepth 30000 in
private theorem p2222 : Good weight ⟨73,28,31114441,1053518274⟩ := join_good p2174 p2198

set_option maxRecDepth 30000 in
private theorem p2223 : Good weight ⟨73,29,36659705,1069173274⟩ := join_good p2175 p2199

set_option maxRecDepth 30000 in
private theorem p2224 : Good weight ⟨73,30,42440905,1081903520⟩ := join_good p2176 p2200

set_option maxRecDepth 30000 in
private theorem p2225 : Good weight ⟨73,31,48716482,1095101068⟩ := join_good p2177 p2201

set_option maxRecDepth 30000 in
private theorem p2226 : Good weight ⟨73,32,28746962,1104165420⟩ := join_good p2178 p2202

set_option maxRecDepth 30000 in
private theorem p2227 : Good weight ⟨73,33,32780888,1116010224⟩ := join_good p2179 p2203

set_option maxRecDepth 30000 in
private theorem p2228 : Good weight ⟨73,34,37857618,1124950397⟩ := join_good p2180 p2204

set_option maxRecDepth 30000 in
private theorem p2229 : Good weight ⟨73,35,44290458,1132427245⟩ := join_good p2181 p2205

set_option maxRecDepth 30000 in
private theorem p2230 : Good weight ⟨73,36,49691317,1140479584⟩ := join_good p2182 p2206

set_option maxRecDepth 30000 in
private theorem p2231 : Good weight ⟨73,37,56339088,1147127355⟩ := join_good p2183 p2207

set_option maxRecDepth 30000 in
private theorem p2232 : Good weight ⟨73,38,64391427,1152528214⟩ := join_good p2184 p2208

set_option maxRecDepth 30000 in
private theorem p2233 : Good weight ⟨73,39,71868275,1158961054⟩ := join_good p2185 p2209

set_option maxRecDepth 30000 in
private theorem p2234 : Good weight ⟨73,40,80808448,1164037784⟩ := join_good p2186 p2210

set_option maxRecDepth 30000 in
private theorem p2235 : Good weight ⟨73,41,92653252,1168071710⟩ := join_good p2187 p2211

set_option maxRecDepth 30000 in
private theorem p2236 : Good weight ⟨73,42,101717604,1148102190⟩ := join_good p2188 p2212

set_option maxRecDepth 30000 in
private theorem p2237 : Good weight ⟨73,43,114915152,1154377767⟩ := join_good p2189 p2213

set_option maxRecDepth 30000 in
private theorem p2238 : Good weight ⟨73,44,127645398,1160158967⟩ := join_good p2190 p2214

set_option maxRecDepth 30000 in
private theorem p2239 : Good weight ⟨73,45,143300398,1165704231⟩ := join_good p2191 p2215

set_option maxRecDepth 30000 in
private theorem p2240 : Good weight ⟨73,46,157569653,1170176244⟩ := join_good p2192 p2216

set_option maxRecDepth 30000 in
private theorem p2241 : Good weight ⟨73,47,173773468,1174453851⟩ := join_good p2193 p2217

set_option maxRecDepth 30000 in
private theorem p2242 : Good weight ⟨73,48,193047592,1178186122⟩ := join_good p2194 p2218

set_option maxRecDepth 30000 in
private theorem p2243 : Good weight ⟨73,49,212128782,1181426940⟩ := join_good p2195 p2219

set_option maxRecDepth 30000 in
private theorem p2244 : Good weight ⟨73,50,236760139,1184368239⟩ := join_good p2196 p2220

set_option maxRecDepth 30000 in
private theorem p2245 : Good weight ⟨73,51,260055827,1186899794⟩ := join_good p2197 p2221

set_option maxRecDepth 30000 in
private theorem p2246 : Good weight ⟨74,29,126522962,1148926795⟩ := move_good p2222 74

set_option maxRecDepth 30000 in
private theorem p2247 : Good weight ⟨74,30,132068226,1164581795⟩ := move_good p2223 74

set_option maxRecDepth 30000 in
private theorem p2248 : Good weight ⟨74,31,137849426,1177312041⟩ := move_good p2224 74

set_option maxRecDepth 30000 in
private theorem p2249 : Good weight ⟨74,32,144125003,1190509589⟩ := move_good p2225 74

set_option maxRecDepth 30000 in
private theorem p2250 : Good weight ⟨74,33,124155483,1199573941⟩ := move_good p2226 74

set_option maxRecDepth 30000 in
private theorem p2251 : Good weight ⟨74,34,128189409,1211418745⟩ := move_good p2227 74

set_option maxRecDepth 30000 in
private theorem p2252 : Good weight ⟨74,35,133266139,1220358918⟩ := move_good p2228 74

set_option maxRecDepth 30000 in
private theorem p2253 : Good weight ⟨74,36,139698979,1227835766⟩ := move_good p2229 74

set_option maxRecDepth 30000 in
private theorem p2254 : Good weight ⟨74,37,145099838,1235888105⟩ := move_good p2230 74

set_option maxRecDepth 30000 in
private theorem p2255 : Good weight ⟨74,38,151747609,1242535876⟩ := move_good p2231 74

set_option maxRecDepth 30000 in
private theorem p2256 : Good weight ⟨74,39,159799948,1247936735⟩ := move_good p2232 74

set_option maxRecDepth 30000 in
private theorem p2257 : Good weight ⟨74,40,167276796,1254369575⟩ := move_good p2233 74

set_option maxRecDepth 30000 in
private theorem p2258 : Good weight ⟨74,41,176216969,1259446305⟩ := move_good p2234 74

set_option maxRecDepth 30000 in
private theorem p2259 : Good weight ⟨74,42,188061773,1263480231⟩ := move_good p2235 74

set_option maxRecDepth 30000 in
private theorem p2260 : Good weight ⟨74,43,197126125,1243510711⟩ := move_good p2236 74

set_option maxRecDepth 30000 in
private theorem p2261 : Good weight ⟨74,44,210323673,1249786288⟩ := move_good p2237 74

set_option maxRecDepth 30000 in
private theorem p2262 : Good weight ⟨74,45,223053919,1255567488⟩ := move_good p2238 74

set_option maxRecDepth 30000 in
private theorem p2263 : Good weight ⟨74,46,238708919,1261112752⟩ := move_good p2239 74

set_option maxRecDepth 30000 in
private theorem p2264 : Good weight ⟨74,47,252978174,1265584765⟩ := move_good p2240 74

set_option maxRecDepth 30000 in
private theorem p2265 : Good weight ⟨74,48,269181989,1269862372⟩ := move_good p2241 74

set_option maxRecDepth 30000 in
private theorem p2266 : Good weight ⟨74,49,288456113,1273594643⟩ := move_good p2242 74

set_option maxRecDepth 30000 in
private theorem p2267 : Good weight ⟨74,50,307537303,1276835461⟩ := move_good p2243 74

set_option maxRecDepth 30000 in
private theorem p2268 : Good weight ⟨74,51,332168660,1279776760⟩ := move_good p2244 74

set_option maxRecDepth 30000 in
private theorem p2269 : Good weight ⟨74,29,36659705,1148926795⟩ := join_good p2223 p2246

set_option maxRecDepth 30000 in
private theorem p2270 : Good weight ⟨74,30,42440905,1164581795⟩ := join_good p2224 p2247

set_option maxRecDepth 30000 in
private theorem p2271 : Good weight ⟨74,31,48716482,1177312041⟩ := join_good p2225 p2248

set_option maxRecDepth 30000 in
private theorem p2272 : Good weight ⟨74,32,28746962,1190509589⟩ := join_good p2226 p2249

set_option maxRecDepth 30000 in
private theorem p2273 : Good weight ⟨74,33,32780888,1199573941⟩ := join_good p2227 p2250

set_option maxRecDepth 30000 in
private theorem p2274 : Good weight ⟨74,34,37857618,1211418745⟩ := join_good p2228 p2251

set_option maxRecDepth 30000 in
private theorem p2275 : Good weight ⟨74,35,44290458,1220358918⟩ := join_good p2229 p2252

set_option maxRecDepth 30000 in
private theorem p2276 : Good weight ⟨74,36,49691317,1227835766⟩ := join_good p2230 p2253

set_option maxRecDepth 30000 in
private theorem p2277 : Good weight ⟨74,37,56339088,1235888105⟩ := join_good p2231 p2254

set_option maxRecDepth 30000 in
private theorem p2278 : Good weight ⟨74,38,64391427,1242535876⟩ := join_good p2232 p2255

set_option maxRecDepth 30000 in
private theorem p2279 : Good weight ⟨74,39,71868275,1247936735⟩ := join_good p2233 p2256

set_option maxRecDepth 30000 in
private theorem p2280 : Good weight ⟨74,40,80808448,1254369575⟩ := join_good p2234 p2257

set_option maxRecDepth 30000 in
private theorem p2281 : Good weight ⟨74,41,92653252,1259446305⟩ := join_good p2235 p2258

set_option maxRecDepth 30000 in
private theorem p2282 : Good weight ⟨74,42,101717604,1263480231⟩ := join_good p2236 p2259

set_option maxRecDepth 30000 in
private theorem p2283 : Good weight ⟨74,43,114915152,1243510711⟩ := join_good p2237 p2260

set_option maxRecDepth 30000 in
private theorem p2284 : Good weight ⟨74,44,127645398,1249786288⟩ := join_good p2238 p2261

set_option maxRecDepth 30000 in
private theorem p2285 : Good weight ⟨74,45,143300398,1255567488⟩ := join_good p2239 p2262

set_option maxRecDepth 30000 in
private theorem p2286 : Good weight ⟨74,46,157569653,1261112752⟩ := join_good p2240 p2263

set_option maxRecDepth 30000 in
private theorem p2287 : Good weight ⟨74,47,173773468,1265584765⟩ := join_good p2241 p2264

set_option maxRecDepth 30000 in
private theorem p2288 : Good weight ⟨74,48,193047592,1269862372⟩ := join_good p2242 p2265

set_option maxRecDepth 30000 in
private theorem p2289 : Good weight ⟨74,49,212128782,1273594643⟩ := join_good p2243 p2266

set_option maxRecDepth 30000 in
private theorem p2290 : Good weight ⟨74,50,236760139,1276835461⟩ := join_good p2244 p2267

set_option maxRecDepth 30000 in
private theorem p2291 : Good weight ⟨74,51,260055827,1279776760⟩ := join_good p2245 p2268

set_option maxRecDepth 30000 in
private theorem p2292 : Good weight ⟨75,30,140162192,1252429282⟩ := move_good p2269 75

set_option maxRecDepth 30000 in
private theorem p2293 : Good weight ⟨75,31,145943392,1268084282⟩ := move_good p2270 75

set_option maxRecDepth 30000 in
private theorem p2294 : Good weight ⟨75,32,152218969,1280814528⟩ := move_good p2271 75

set_option maxRecDepth 30000 in
private theorem p2295 : Good weight ⟨75,33,132249449,1294012076⟩ := move_good p2272 75

set_option maxRecDepth 30000 in
private theorem p2296 : Good weight ⟨75,34,136283375,1303076428⟩ := move_good p2273 75

set_option maxRecDepth 30000 in
private theorem p2297 : Good weight ⟨75,35,141360105,1314921232⟩ := move_good p2274 75

set_option maxRecDepth 30000 in
private theorem p2298 : Good weight ⟨75,36,147792945,1323861405⟩ := move_good p2275 75

set_option maxRecDepth 30000 in
private theorem p2299 : Good weight ⟨75,37,153193804,1331338253⟩ := move_good p2276 75

set_option maxRecDepth 30000 in
private theorem p2300 : Good weight ⟨75,38,159841575,1339390592⟩ := move_good p2277 75

set_option maxRecDepth 30000 in
private theorem p2301 : Good weight ⟨75,39,167893914,1346038363⟩ := move_good p2278 75

set_option maxRecDepth 30000 in
private theorem p2302 : Good weight ⟨75,40,175370762,1351439222⟩ := move_good p2279 75

set_option maxRecDepth 30000 in
private theorem p2303 : Good weight ⟨75,41,184310935,1357872062⟩ := move_good p2280 75

set_option maxRecDepth 30000 in
private theorem p2304 : Good weight ⟨75,42,196155739,1362948792⟩ := move_good p2281 75

set_option maxRecDepth 30000 in
private theorem p2305 : Good weight ⟨75,43,205220091,1366982718⟩ := move_good p2282 75

set_option maxRecDepth 30000 in
private theorem p2306 : Good weight ⟨75,44,218417639,1347013198⟩ := move_good p2283 75

set_option maxRecDepth 30000 in
private theorem p2307 : Good weight ⟨75,45,231147885,1353288775⟩ := move_good p2284 75

set_option maxRecDepth 30000 in
private theorem p2308 : Good weight ⟨75,46,246802885,1359069975⟩ := move_good p2285 75

set_option maxRecDepth 30000 in
private theorem p2309 : Good weight ⟨75,47,261072140,1364615239⟩ := move_good p2286 75

set_option maxRecDepth 30000 in
private theorem p2310 : Good weight ⟨75,48,277275955,1369087252⟩ := move_good p2287 75

set_option maxRecDepth 30000 in
private theorem p2311 : Good weight ⟨75,49,296550079,1373364859⟩ := move_good p2288 75

set_option maxRecDepth 30000 in
private theorem p2312 : Good weight ⟨75,50,315631269,1377097130⟩ := move_good p2289 75

set_option maxRecDepth 30000 in
private theorem p2313 : Good weight ⟨75,51,340262626,1380337948⟩ := move_good p2290 75

set_option maxRecDepth 30000 in
private theorem p2314 : Good weight ⟨75,30,42440905,1252429282⟩ := join_good p2270 p2292

set_option maxRecDepth 30000 in
private theorem p2315 : Good weight ⟨75,31,48716482,1268084282⟩ := join_good p2271 p2293

set_option maxRecDepth 30000 in
private theorem p2316 : Good weight ⟨75,32,28746962,1280814528⟩ := join_good p2272 p2294

set_option maxRecDepth 30000 in
private theorem p2317 : Good weight ⟨75,33,32780888,1294012076⟩ := join_good p2273 p2295

set_option maxRecDepth 30000 in
private theorem p2318 : Good weight ⟨75,34,37857618,1303076428⟩ := join_good p2274 p2296

set_option maxRecDepth 30000 in
private theorem p2319 : Good weight ⟨75,35,44290458,1314921232⟩ := join_good p2275 p2297

set_option maxRecDepth 30000 in
private theorem p2320 : Good weight ⟨75,36,49691317,1323861405⟩ := join_good p2276 p2298

set_option maxRecDepth 30000 in
private theorem p2321 : Good weight ⟨75,37,56339088,1331338253⟩ := join_good p2277 p2299

set_option maxRecDepth 30000 in
private theorem p2322 : Good weight ⟨75,38,64391427,1339390592⟩ := join_good p2278 p2300

set_option maxRecDepth 30000 in
private theorem p2323 : Good weight ⟨75,39,71868275,1346038363⟩ := join_good p2279 p2301

set_option maxRecDepth 30000 in
private theorem p2324 : Good weight ⟨75,40,80808448,1351439222⟩ := join_good p2280 p2302

set_option maxRecDepth 30000 in
private theorem p2325 : Good weight ⟨75,41,92653252,1357872062⟩ := join_good p2281 p2303

set_option maxRecDepth 30000 in
private theorem p2326 : Good weight ⟨75,42,101717604,1362948792⟩ := join_good p2282 p2304

set_option maxRecDepth 30000 in
private theorem p2327 : Good weight ⟨75,43,114915152,1366982718⟩ := join_good p2283 p2305

set_option maxRecDepth 30000 in
private theorem p2328 : Good weight ⟨75,44,127645398,1347013198⟩ := join_good p2284 p2306

set_option maxRecDepth 30000 in
private theorem p2329 : Good weight ⟨75,45,143300398,1353288775⟩ := join_good p2285 p2307

set_option maxRecDepth 30000 in
private theorem p2330 : Good weight ⟨75,46,157569653,1359069975⟩ := join_good p2286 p2308

set_option maxRecDepth 30000 in
private theorem p2331 : Good weight ⟨75,47,173773468,1364615239⟩ := join_good p2287 p2309

set_option maxRecDepth 30000 in
private theorem p2332 : Good weight ⟨75,48,193047592,1369087252⟩ := join_good p2288 p2310

set_option maxRecDepth 30000 in
private theorem p2333 : Good weight ⟨75,49,212128782,1373364859⟩ := join_good p2289 p2311

set_option maxRecDepth 30000 in
private theorem p2334 : Good weight ⟨75,50,236760139,1377097130⟩ := join_good p2290 p2312

set_option maxRecDepth 30000 in
private theorem p2335 : Good weight ⟨75,51,260055827,1380337948⟩ := join_good p2291 p2313

set_option maxRecDepth 30000 in
private theorem p2336 : Good weight ⟨76,31,150178245,1360166622⟩ := move_good p2314 76

set_option maxRecDepth 30000 in
private theorem p2337 : Good weight ⟨76,32,156453822,1375821622⟩ := move_good p2315 76

set_option maxRecDepth 30000 in
private theorem p2338 : Good weight ⟨76,33,136484302,1388551868⟩ := move_good p2316 76

set_option maxRecDepth 30000 in
private theorem p2339 : Good weight ⟨76,34,140518228,1401749416⟩ := move_good p2317 76

set_option maxRecDepth 30000 in
private theorem p2340 : Good weight ⟨76,35,145594958,1410813768⟩ := move_good p2318 76

set_option maxRecDepth 30000 in
private theorem p2341 : Good weight ⟨76,36,152027798,1422658572⟩ := move_good p2319 76

set_option maxRecDepth 30000 in
private theorem p2342 : Good weight ⟨76,37,157428657,1431598745⟩ := move_good p2320 76

set_option maxRecDepth 30000 in
private theorem p2343 : Good weight ⟨76,38,164076428,1439075593⟩ := move_good p2321 76

set_option maxRecDepth 30000 in
private theorem p2344 : Good weight ⟨76,39,172128767,1447127932⟩ := move_good p2322 76

set_option maxRecDepth 30000 in
private theorem p2345 : Good weight ⟨76,40,179605615,1453775703⟩ := move_good p2323 76

set_option maxRecDepth 30000 in
private theorem p2346 : Good weight ⟨76,41,188545788,1459176562⟩ := move_good p2324 76

set_option maxRecDepth 30000 in
private theorem p2347 : Good weight ⟨76,42,200390592,1465609402⟩ := move_good p2325 76

set_option maxRecDepth 30000 in
private theorem p2348 : Good weight ⟨76,43,209454944,1470686132⟩ := move_good p2326 76

set_option maxRecDepth 30000 in
private theorem p2349 : Good weight ⟨76,44,222652492,1474720058⟩ := move_good p2327 76

set_option maxRecDepth 30000 in
private theorem p2350 : Good weight ⟨76,45,235382738,1454750538⟩ := move_good p2328 76

set_option maxRecDepth 30000 in
private theorem p2351 : Good weight ⟨76,46,251037738,1461026115⟩ := move_good p2329 76

set_option maxRecDepth 30000 in
private theorem p2352 : Good weight ⟨76,47,265306993,1466807315⟩ := move_good p2330 76

set_option maxRecDepth 30000 in
private theorem p2353 : Good weight ⟨76,48,281510808,1472352579⟩ := move_good p2331 76

set_option maxRecDepth 30000 in
private theorem p2354 : Good weight ⟨76,49,300784932,1476824592⟩ := move_good p2332 76

set_option maxRecDepth 30000 in
private theorem p2355 : Good weight ⟨76,50,319866122,1481102199⟩ := move_good p2333 76

set_option maxRecDepth 30000 in
private theorem p2356 : Good weight ⟨76,51,344497479,1484834470⟩ := move_good p2334 76

set_option maxRecDepth 30000 in
private theorem p2357 : Good weight ⟨76,31,48716482,1360166622⟩ := join_good p2315 p2336

set_option maxRecDepth 30000 in
private theorem p2358 : Good weight ⟨76,32,28746962,1375821622⟩ := join_good p2316 p2337

set_option maxRecDepth 30000 in
private theorem p2359 : Good weight ⟨76,33,32780888,1388551868⟩ := join_good p2317 p2338

set_option maxRecDepth 30000 in
private theorem p2360 : Good weight ⟨76,34,37857618,1401749416⟩ := join_good p2318 p2339

set_option maxRecDepth 30000 in
private theorem p2361 : Good weight ⟨76,35,44290458,1410813768⟩ := join_good p2319 p2340

set_option maxRecDepth 30000 in
private theorem p2362 : Good weight ⟨76,36,49691317,1422658572⟩ := join_good p2320 p2341

set_option maxRecDepth 30000 in
private theorem p2363 : Good weight ⟨76,37,56339088,1431598745⟩ := join_good p2321 p2342

set_option maxRecDepth 30000 in
private theorem p2364 : Good weight ⟨76,38,64391427,1439075593⟩ := join_good p2322 p2343

set_option maxRecDepth 30000 in
private theorem p2365 : Good weight ⟨76,39,71868275,1447127932⟩ := join_good p2323 p2344

set_option maxRecDepth 30000 in
private theorem p2366 : Good weight ⟨76,40,80808448,1453775703⟩ := join_good p2324 p2345

set_option maxRecDepth 30000 in
private theorem p2367 : Good weight ⟨76,41,92653252,1459176562⟩ := join_good p2325 p2346

set_option maxRecDepth 30000 in
private theorem p2368 : Good weight ⟨76,42,101717604,1465609402⟩ := join_good p2326 p2347

set_option maxRecDepth 30000 in
private theorem p2369 : Good weight ⟨76,43,114915152,1470686132⟩ := join_good p2327 p2348

set_option maxRecDepth 30000 in
private theorem p2370 : Good weight ⟨76,44,127645398,1474720058⟩ := join_good p2328 p2349

set_option maxRecDepth 30000 in
private theorem p2371 : Good weight ⟨76,45,143300398,1454750538⟩ := join_good p2329 p2350

set_option maxRecDepth 30000 in
private theorem p2372 : Good weight ⟨76,46,157569653,1461026115⟩ := join_good p2330 p2351

set_option maxRecDepth 30000 in
private theorem p2373 : Good weight ⟨76,47,173773468,1466807315⟩ := join_good p2331 p2352

set_option maxRecDepth 30000 in
private theorem p2374 : Good weight ⟨76,48,193047592,1472352579⟩ := join_good p2332 p2353

set_option maxRecDepth 30000 in
private theorem p2375 : Good weight ⟨76,49,212128782,1476824592⟩ := join_good p2333 p2354

set_option maxRecDepth 30000 in
private theorem p2376 : Good weight ⟨76,50,236760139,1481102199⟩ := join_good p2334 p2355

set_option maxRecDepth 30000 in
private theorem p2377 : Good weight ⟨76,51,260055827,1484834470⟩ := join_good p2335 p2356

set_option maxRecDepth 30000 in
private theorem p2378 : Good weight ⟨77,32,165312036,1476762176⟩ := move_good p2357 77

set_option maxRecDepth 30000 in
private theorem p2379 : Good weight ⟨77,33,145342516,1492417176⟩ := move_good p2358 77

set_option maxRecDepth 30000 in
private theorem p2380 : Good weight ⟨77,34,149376442,1505147422⟩ := move_good p2359 77

set_option maxRecDepth 30000 in
private theorem p2381 : Good weight ⟨77,35,154453172,1518344970⟩ := move_good p2360 77

set_option maxRecDepth 30000 in
private theorem p2382 : Good weight ⟨77,32,28746962,1476762176⟩ := join_good p2358 p2378

set_option maxRecDepth 30000 in
private theorem p2383 : Good weight ⟨77,33,32780888,1492417176⟩ := join_good p2359 p2379

set_option maxRecDepth 30000 in
private theorem p2384 : Good weight ⟨77,34,37857618,1505147422⟩ := join_good p2360 p2380

set_option maxRecDepth 30000 in
private theorem p2385 : Good weight ⟨77,35,44290458,1518344970⟩ := join_good p2361 p2381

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
theorem coverage : OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro k q first last lower upper
  interval_cases k
  · exact primeSums (n:=77) (by decide) (p2382 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=77) (by decide) (p2383 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=77) (by decide) (p2384 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=77) (by decide) (p2385 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=76) (by decide) (p2362 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=76) (by decide) (p2363 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=76) (by decide) (p2364 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=76) (by decide) (p2365 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=76) (by decide) (p2366 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=76) (by decide) (p2367 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=76) (by decide) (p2368 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=76) (by decide) (p2369 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=76) (by decide) (p2370 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=76) (by decide) (p2371 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=76) (by decide) (p2372 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=76) (by decide) (p2373 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=76) (by decide) (p2374 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=76) (by decide) (p2375 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=76) (by decide) (p2376 q lower (le_trans upper (by decide)))
  · exact primeSums (n:=76) (by decide) (p2377 q lower (le_trans upper (by decide)))
end NoeMiddleCardinality

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H1_R1.H4 := NoeMiddleCardinality.coverage
