import OMAStatements.S_oeis_a175809

/-!
A shortest superstring at a power of two is a binary de Bruijn cycle cut
immediately after its unique all-zero block. Disjoint initial zero runs give
the length bound. Removing a zero or shortening the unique longest one run
relates the neighboring sets of shortest strings. For the de Bruijn count,
we average a rooted determinant over the independent binary switches.
The resulting fair shift has a uniform distribution after one word length.
-/

namespace OMA.A175809
open Finset

/-- The positions from a selected leading one through its initial zero run are disjoint. -/
theorem charge_places {α : Type*} {C : Finset α} {s : List Bool} {start size : α → ℕ}
    (inj : Set.InjOn start C) (lead : ∀ w ∈ C, s[start w]? = some true)
    (inside : ∀ w ∈ C, ∀ j, start w < j → j < start w + size w → s[j]? = some false)
    (fits : ∀ w ∈ C, start w + size w ≤ s.length) :
    ∑ w ∈ C, size w ≤ s.length := by
  classical
  let P (w : α) := Ico (start w) (start w + size w)
  have dis : (C : Set α).PairwiseDisjoint P := by
    intro w hw v hv ne
    apply disjoint_left.mpr
    intro j hj hj'
    have a := mem_Ico.mp hj
    have b := mem_Ico.mp hj'
    have sn : start w ≠ start v := fun e => ne (inj hw hv e)
    rcases lt_or_gt_of_ne sn with h | h
    · have z := inside w hw (start v) h (by omega)
      simp [lead v hv] at z
    · have z := inside v hv (start w) h (by omega)
      simp [lead w hw] at z
  have sub : C.biUnion P ⊆ range s.length := by
    intro j hj
    obtain ⟨w,hw,hj⟩ := mem_biUnion.mp hj
    exact mem_range.mpr ((mem_Ico.mp hj).2.trans_le (fits w hw))
  have le := card_le_card sub
  rw [card_range,card_biUnion dis] at le
  simpa [P] using le

def zeros : List Bool → ℕ
  | [] => 0
  | false::t => zeros t + 1
  | true::_ => 0

private theorem zeros_split (t : List Bool) : ∃ u, t = List.replicate (zeros t) false ++ u := by
  induction t with
  | nil => exact ⟨[],rfl⟩
  | cons b t ih =>
    cases b with
    | true => exact ⟨_,rfl⟩
    | false =>
      obtain ⟨u,hu⟩ := ih
      exact ⟨u,by simpa [zeros,List.replicate_succ] using congrArg (false :: ·) hu⟩

/-- An occurrence exposes the selected one and all the immediately following zeros. -/
private theorem occurrence_charge (s pre t post : List Bool) (h : s = pre ++ (true::t) ++ post) :
    s[pre.length]? = some true ∧
    (∀ j, pre.length<j → j<pre.length+(1+zeros t) → s[j]?=some false) ∧
    pre.length+(1+zeros t) ≤ s.length := by
  obtain ⟨u,hu⟩ := zeros_split t
  have zz : zeros t ≤ t.length := by
    have e := congrArg List.length hu
    simp only [List.length_append,List.length_replicate] at e
    omega
  subst s
  constructor
  · simp [List.append_assoc]
  constructor
  · intro j hlo hhi
    have hj : j-pre.length-1 < zeros t := by omega
    have neq : j-pre.length ≠ 0 := by omega
    rw [List.append_assoc,List.getElem?_append_right (by omega),List.getElem?_append_left (by simp; omega)]
    rw [show j-pre.length = (j-pre.length-1)+1 by omega,List.getElem?_cons_succ,hu]
    rw [List.getElem?_append_left (by simpa using hj)]
    simp [hj]
  · simp
    omega

def tails : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k+1 => ((tails k).image (false :: ·)) ∪ ((tails k).image (true :: ·))

theorem mem_tails {k : ℕ} {t : List Bool} : t ∈ tails k ↔ t.length=k := by
  induction k generalizing t with
  | zero => simp [tails]
  | succ k ih =>
    cases t with
    | nil => simp [tails]
    | cons b t => cases b <;> simp [tails,ih]

private theorem split_tails (k : ℕ) :
    Disjoint ((tails k).image (false :: ·)) ((tails k).image (true :: ·)) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  simp at hy

theorem card_tails (k : ℕ) : (tails k).card = 2^k := by
  induction k with
  | zero => simp [tails]
  | succ k ih =>
    rw [tails,card_union_of_disjoint (split_tails k),card_image_of_injective _ List.cons_injective,
      card_image_of_injective _ List.cons_injective,ih,pow_succ]; omega

theorem weight_tails (k : ℕ) : (∑ w ∈ tails k, (1+zeros w)) + 1 = 2^(k+1) := by
  induction k with
  | zero => simp [tails,zeros]
  | succ k ih =>
    rw [tails,sum_union (split_tails k),sum_image (fun _ _ _ _ h => List.cons.inj h |>.2),
      sum_image (fun _ _ _ _ h => List.cons.inj h |>.2)]
    simp only [zeros,add_zero,sum_const,nsmul_eq_mul,mul_one,card_tails]
    simp_rw [show ∀ x : ℕ, 1+(x+1) = (1+x)+1 from fun _ => by omega]
    rw [sum_add_distrib]
    simp only [sum_const,nsmul_eq_mul,mul_one,card_tails]
    rw [pow_succ (2:ℕ) (k+1),pow_succ]
    rw [pow_succ] at ih
    simp only [Nat.cast_id] 
    omega

/-- The same bound allows extending a distinguished block, provided its initial
tail still identifies the word. -/
theorem word_bound {C : Finset (List Bool)} {k : ℕ} {s : List Bool}
    (g : List Bool → List Bool) (lengths : ∀ w ∈ C, w.length = k)
    (prefixes : ∀ w ∈ C, (g w).take k = w)
    (occ : ∀ w ∈ C, (true :: g w) <:+: s) :
    ∑ w ∈ C, (1+zeros (g w)) ≤ s.length := by
  classical
  have split (w) (hw : w ∈ C) : ∃ pre post, s = pre ++ (true :: g w) ++ post := by
    obtain ⟨u,v,h⟩ := occ w hw
    exact ⟨u,v,h.symm⟩
  choose pre post hs using split
  let start (w : List Bool) := if h : w ∈ C then (pre w h).length else 0
  have decode (w) (hw : w ∈ C) : ((s.drop (start w+1)).take k) = w := by
    have en := congrArg List.length (prefixes w hw)
    simp only [List.length_take,lengths w hw] at en
    rw [hs w hw]
    simp only [start,dif_pos hw,List.append_assoc,List.drop_append,
      List.drop_eq_nil_of_le (show (pre w hw).length ≤ (pre w hw).length+1 by omega),List.nil_append]
    simpa [List.take_append_of_le_length (show k≤(g w).length by omega)] using prefixes w hw
  apply charge_places (start := start)
  · intro w hw v hv eq
    rw [← decode w hw,← decode v hv,eq]
  · intro w hw
    simpa [start,hw] using (occurrence_charge _ _ _ _ (hs w hw)).1
  · intro w hw
    simpa [start,hw] using (occurrence_charge _ _ _ _ (hs w hw)).2.1
  · intro w hw
    simpa [start,hw] using (occurrence_charge _ _ _ _ (hs w hw)).2.2

theorem full_bound {k : ℕ} {s : List Bool} (occ : ∀ w ∈ tails k, (true :: w) <:+: s) :
    2^(k+1) ≤ s.length+1 := by
  have h := word_bound (C:=tails k) id (fun _ h => mem_tails.mp h)
    (fun w h => by simp [id,← mem_tails.mp h]) occ
  have t := weight_tails k
  simp only [id_eq] at h
  omega

@[simp] theorem zeros_replicate (k : ℕ) : zeros (List.replicate k false) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,zeros,ih]

theorem power_bound {k : ℕ} {s : List Bool}
    (occ : ∀ w ∈ tails k, (true :: w) <:+: s)
    (long : (true :: List.replicate (k+1) false) <:+: s) : 2^(k+1) ≤ s.length := by
  classical
  let z := List.replicate k false
  have mem : z ∈ tails k := mem_tails.mpr (List.length_replicate ..)
  let g := fun w : List Bool => if w=z then List.replicate (k+1) false else w
  have h := word_bound (C:=tails k) g (fun _ h => mem_tails.mp h) (by
    intro w hw
    by_cases eq : w=z
    · subst w; simp [g,z]
    · simp [g,eq,← mem_tails.mp hw]) (by
    intro w hw
    by_cases eq : w=z
    · simpa [g,eq] using long
    · simpa [g,eq] using occ w hw)
  have ident : (∑ w ∈ tails k, (1+zeros (g w))) = (∑ w ∈ tails k, (1+zeros w))+1 := by
    rw [← add_sum_erase (tails k) _ mem, ← add_sum_erase (tails k) (fun w => 1+zeros w) mem]
    have rest : ∑ w ∈ (tails k).erase z, (1+zeros (g w)) =
        ∑ w ∈ (tails k).erase z, (1+zeros w) := sum_congr rfl (fun w hw => by simp [g,(mem_erase.mp hw).1])
    rw [rest]
    simp [g,z]
    omega
  rwa [ident,weight_tails] at h

end OMA.A175809

namespace OMA.A175809
open OMA.S_oeis_a175809

private def digitsOf (t : List Bool) : List ℕ := (t.map Bool.toNat).reverse ++ [1]

def wordValue (t : List Bool) : ℕ := Nat.ofDigits 2 (digitsOf t)

private theorem digit_lt {t : List Bool} {v : ℕ} (h : v ∈ digitsOf t) : v < 2 := by
  simp only [digitsOf,List.mem_append,List.mem_reverse,List.mem_map,List.mem_singleton] at h
  rcases h with ⟨b,_,rfl⟩|rfl
  · cases b <;> decide
  · decide

theorem word_spec (t : List Bool) : 0 < wordValue t ∧ wordValue t < 2^(t.length+1) ∧
    bin (wordValue t) = true :: t := by
  have low : 0 < wordValue t := by
    simp only [wordValue,digitsOf,Nat.ofDigits_append,Nat.ofDigits_singleton,mul_one]
    positivity
  have high := Nat.ofDigits_lt_base_pow_length (l:=digitsOf t) (by decide : 1<2)
    (fun _ h => digit_lt h)
  have dig : (2:ℕ).digits (wordValue t) = digitsOf t := Nat.digits_ofDigits 2 (by decide) _
    (fun _ h => digit_lt h) (fun _ => by simp [digitsOf])
  refine ⟨low,by simpa [wordValue,digitsOf] using high,?_⟩
  rw [bin,dig]
  simp [digitsOf,List.map_map,Function.comp_def]

theorem bin_two_pow (k : ℕ) : bin (2^k) = true :: List.replicate k false := by
  have digits := Nat.digits_base_pow_mul (b:=2) (k:=k) (m:=1) (by decide) (by decide)
  rw [mul_one] at digits
  rw [bin,digits]
  norm_num

theorem all_windows {k : ℕ} {s : List Bool} (hs : IsSuper (2^(k+1)-1) s) :
    ∀ w ∈ tails k, (true::w) <:+: s := by
  intro w hw
  obtain ⟨lo,hi,eq⟩ := word_spec w
  rw [mem_tails.mp hw] at hi
  rw [← eq]
  exact hs _ lo (by omega)

theorem super_pred_length (n : ℕ) (hn : 1≤n) {s : List Bool} (hs : IsSuper (2^n-1) s) :
    2^n-1 ≤ s.length := by
  cases n with
  | zero => omega
  | succ k => have h := full_bound (all_windows hs); omega

theorem super_power_length (n : ℕ) (hn : 1≤n) {s : List Bool} (hs : IsSuper (2^n) s) :
    2^n ≤ s.length := by
  cases n with
  | zero => omega
  | succ k =>
    apply power_bound (all_windows (fun v lo hi => hs v lo (by omega)))
    rw [← bin_two_pow]
    exact hs _ (Nat.one_le_pow _ _ (by decide)) le_rfl

theorem exists_super (b : ℕ) : ∃ s, IsSuper b s :=
  ⟨((List.range (b+1)).map bin).flatten,fun k _ h => List.infix_of_mem_flatten
    (List.mem_map_of_mem (List.mem_range.mpr (show k<b+1 by omega)))⟩

theorem minLen_power_lb (n : ℕ) (hn : 1≤n) :
    2^n ≤ minLen (2^n) := by
  apply le_csInf
  · obtain ⟨s,hs⟩ := exists_super (2^n)
    exact ⟨_,s,rfl,hs⟩
  · rintro _ ⟨s,rfl,hs⟩
    exact super_power_length n hn hs

end OMA.A175809

namespace OMA.A175809
open Finset OMA.S_oeis_a175809

theorem wordValue_snoc (w : List Bool) (b : Bool) :
    wordValue (w++[b]) = 2*wordValue w + b.toNat := by
  simp [wordValue,digitsOf,Nat.ofDigits_cons,add_comm]

theorem wordValue_ones (k : ℕ) : wordValue (List.replicate k true)+1 = 2^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [List.replicate_succ',wordValue_snoc,pow_succ (2:ℕ) (k+1)]
    change 2*wordValue (List.replicate k true)+1+1 = _
    omega

theorem wordValue_injective : Function.Injective wordValue := by
  intro u v eq
  have h := congrArg bin eq
  rw [(word_spec u).2.2,(word_spec v).2.2] at h
  exact (List.cons.inj h).2

theorem windows_pred_two (k : ℕ) {s : List Bool} (hs : IsSuper (2^(k+1)-2) s) :
    ∀ w ∈ (tails k).erase (List.replicate k true), (true::w) <:+: s := by
  intro w hw
  obtain ⟨ne,mem⟩ := mem_erase.mp hw
  obtain ⟨pos,lt,eq⟩ := word_spec w
  rw [mem_tails.mp mem] at lt
  have diff := wordValue_injective.ne ne
  have max := wordValue_ones k
  rw [← eq]
  exact hs _ pos (by omega)

theorem super_pred_two_length (n : ℕ) (hn : 2≤n) {s : List Bool}
    (hs : IsSuper (2^n-2) s) : 2^n-2 ≤ s.length := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  let z := List.replicate k true
  have m : z ∈ tails k := mem_tails.mpr (List.length_replicate ..)
  let C := (tails k).erase z
  have lens (w) (hw : w ∈ C) : w.length=k := mem_tails.mp (mem_erase.mp hw).2
  have charge := word_bound (C:=C) id lens (fun w hw => by simp [id,←lens w hw])
    (windows_pred_two k hs)
  have sum := weight_tails k
  rw [← add_sum_erase (tails k) _ m] at sum
  have z0 : zeros z = 0 := by
    cases k with
    | zero => rfl
    | succ j => rw [show z= true::List.replicate j true by simp [z,List.replicate_succ]]; rfl
  simp only [z0,add_zero] at sum
  simp only [id_eq,C] at charge
  omega

end OMA.A175809

namespace OMA.A175809
open Finset OMA.S_oeis_a175809

/-- The last two ones of a word cannot pay for any of its length-three-or-longer windows. -/
theorem two_free_ones {C : Finset (List Bool)} {k : ℕ} (hk : 2≤k) (pre : List Bool)
    (lens : ∀ w ∈ C, w.length=k)
    (occ : ∀ w ∈ C, (true::w) <:+: pre++[true,true]) :
    ∑ w ∈ C, (1+zeros w) ≤ pre.length := by
  classical
  let s := pre++[true,true]
  have split (w) (hw : w∈C) : ∃ u v : List Bool, s=u++(true::w)++v := by
    obtain ⟨u,v,h⟩ := occ w hw
    exact ⟨u,v,h.symm⟩
  choose u v hs using split
  let start (w : List Bool) := if h : w∈C then (u w h).length else 0
  have len (w) (hw : w∈C) : start w+k+1 ≤ s.length := by
    rw [hs w hw]
    simp [start,hw,lens w hw]
  have start_lt (w) (hw : w∈C) : start w<pre.length := by
    have h := len w hw
    simp only [s,List.length_append,List.length_cons,List.length_nil] at h
    omega
  have decode (w) (hw : w∈C) : (s.drop (start w+1)).take k=w := by
    rw [hs w hw]
    simp [start,hw,List.append_assoc,List.drop_append,
      List.drop_eq_nil_of_le (show (u w hw).length ≤ (u w hw).length+1 by omega),
      ←lens w hw]
  have inner (w) (hw : w∈C) : ∀ j, start w<j → j<start w+(1+zeros w) → s[j]?=some false := by
    simpa only [start,dif_pos hw] using (occurrence_charge _ _ _ _ (hs w hw)).2.1
  apply charge_places (start:=start) (s:=pre)
  · intro w hw v hv eq
    rw [←decode w hw,←decode v hv,eq]
  · intro w hw
    have h : s[start w]? = some true := by
      simpa only [start,dif_pos hw] using (occurrence_charge _ _ _ _ (hs w hw)).1
    simpa [s,List.getElem?_append_left (start_lt w hw)] using h
  · intro w hw j hlo hhi
    have endBound : start w+(1+zeros w) ≤ pre.length := by
      by_contra! h
      have z := inner w hw pre.length (start_lt w hw) h
      simp [s] at z
    simpa only [s,List.getElem?_append_left (show j<pre.length by omega)] using inner w hw j hlo hhi
  · intro w hw
    by_contra! h
    have z := inner w hw pre.length (start_lt w hw) h
    simp [s] at z

private theorem initial_ones (t : List Bool) :
    ∃ j, t = List.replicate j true ∨ ∃ r, t=List.replicate j true ++ false::r := by
  induction t with
  | nil => exact ⟨0,Or.inl rfl⟩
  | cons b t ih =>
    cases b with
    | false => exact ⟨0,Or.inr ⟨_,rfl⟩⟩
    | true =>
      obtain ⟨j,h|⟨r,h⟩⟩ := ih
      · exact ⟨j+1,Or.inl (by rw [List.replicate_succ,h])⟩
      · exact ⟨j+1,Or.inr ⟨r,by rw [List.replicate_succ,h]; rfl⟩⟩

private theorem run_at_end {k : ℕ} {s : List Bool} (hk : 2≤k)
    (yes : List.replicate k true <:+: s)
    (no : ¬ (List.replicate k true ++ [false]) <:+: s) : ∃ pre, s=pre++[true,true] := by
  obtain ⟨u,t,rfl⟩ := yes
  obtain ⟨j,e|⟨r,e⟩⟩ := initial_ones t
  · subst t
    have eq : k+j = (k+j-2)+2 := by omega
    refine ⟨u++List.replicate (k+j-2) true,?_⟩
    rw [List.append_assoc,←List.replicate_add,eq,List.replicate_add]
    simp [List.append_assoc]
  · subst t
    exfalso
    apply no
    refine ⟨u++List.replicate j true,r,?_⟩
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    rw [← List.append_assoc (List.replicate j true), ←List.replicate_add,
      ←List.append_assoc (List.replicate k true),←List.replicate_add,Nat.add_comm j k]

/-- At length at most 2^n−2, the requirements up through 2^n−3 already force
the binary representation of 2^n−2. -/
theorem pred_three_forces_two (n : ℕ) (hn : 3≤n) {s : List Bool}
    (hs : IsSuper (2^n-3) s) (short : s.length≤2^n-2) : IsSuper (2^n-2) s := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+3 := ⟨n-3,by omega⟩
  let k := j+2
  let N := 2^(j+3)
  let z := List.replicate k true
  let b := List.replicate (j+1) true ++ [false]
  let small := wordValue (List.replicate (j+1) true)
  have Nsplit : N = 2^(j+2)*2 := pow_succ ..
  have spos : 1 ≤ small := (word_spec _).1
  have sval : small+1=2^(j+2) := wordValue_ones (j+1)
  have bv : wordValue b + 2=N := by
    dsimp only [b]
    rw [wordValue_snoc]
    change 2*small+0+2=N
    omega
  have zv : wordValue z+1=N := wordValue_ones k
  have bz : b ≠ z := fun eq => by rw [eq] at bv; omega
  have zm : z ∈ tails k := mem_tails.mpr (List.length_replicate ..)
  have bm : b ∈ (tails k).erase z := mem_erase.mpr ⟨bz,mem_tails.mpr (by simp [b,k])⟩
  let C := ((tails k).erase z).erase b
  have lens (w) (hw : w∈C) : w.length=k :=
    mem_tails.mp (mem_erase.mp (mem_erase.mp hw).2).2
  have occ (w) (hw : w∈C) : (true::w) <:+: s := by
    have neq1 := wordValue_injective.ne (mem_erase.mp hw).1
    have neq2 := wordValue_injective.ne (mem_erase.mp (mem_erase.mp hw).2).1
    obtain ⟨pos,hi,eq⟩ := word_spec w
    rw [lens w hw] at hi
    change wordValue w < N at hi
    rw [←eq]
    apply hs _ pos
    change wordValue w ≤ N-3
    omega
  have weight : (∑ w ∈ C, (1+zeros w)) + 3 = N := by
    have h := weight_tails k
    rw [←add_sum_erase (tails k) _ zm,←add_sum_erase ((tails k).erase z) _ bm] at h
    have z0 : zeros z=0 := by
      rw [show z=true::List.replicate (j+1) true by simp [z,k,List.replicate_succ]]; rfl
    have b0 : zeros b=0 := by simp [b,List.replicate_succ,zeros]
    change 1+zeros z+(1+zeros b+(∑ w ∈ C, (1+zeros w)))+1=N at h
    omega
  have yes : List.replicate k true <:+: s := by
    have eq : bin small = List.replicate k true := by
      rw [(word_spec _).2.2]; simp [k,List.replicate_succ]
    rw [←eq]
    exact hs _ spos (by change small≤N-3; omega)
  have missing : (List.replicate k true ++ [false]) <:+: s := by
    by_contra no
    obtain ⟨pre,sp⟩ := run_at_end (by simp [k]) yes no
    have charge := two_free_ones (by simp [k] : 2≤k) pre lens (by simpa only [←sp] using occ)
    change s.length ≤ N-2 at short
    rw [sp,List.length_append] at short
    change pre.length+2 ≤ N-2 at short
    omega
  intro v hv hvn
  by_cases lo : v≤2^(j+3)-3
  · exact hs v hv lo
  · have eq : v=wordValue b := by change v≤N-2 at hvn; change ¬v≤N-3 at lo; omega
    rw [eq,(word_spec _).2.2]
    simpa [b,k,List.replicate_succ] using missing

theorem exists_shortest (b : ℕ) : ∃ s, s.length = minLen b ∧ IsSuper b s := by
  obtain ⟨s,hs⟩ := exists_super b
  have h : ∃ L, L∈{L : ℕ | ∃ t, t.length=L ∧ IsSuper b t} := ⟨_,s,rfl,hs⟩
  exact Nat.sInf_mem h

theorem equal_pred_three (n : ℕ) (hn : 3≤n) (upper : minLen (2^n-2) ≤ 2^n-2) :
    a (2^n-3) = a (2^n-2) := by
  let b := 2^n-2
  let c := 2^n-3
  have cb : c≤b := by dsimp [c,b]; omega
  have restrict (s : List Bool) (h : IsSuper b s) : IsSuper c s := fun i lo hi => h i lo (hi.trans cb)
  obtain ⟨t,lt,ht⟩ := exists_shortest b
  have cm : minLen c ≤ minLen b := Nat.sInf_le ⟨t,lt,restrict t ht⟩
  obtain ⟨u,lu,hu⟩ := exists_shortest c
  have um : IsSuper b u := pred_three_forces_two n hn hu (lu.trans_le (cm.trans upper))
  have eq : minLen b = minLen c := le_antisymm (Nat.sInf_le ⟨u,lu,um⟩) cm
  change Set.ncard {s : List Bool | s.length=minLen c ∧ IsSuper c s} =
    Set.ncard {s : List Bool | s.length=minLen b ∧ IsSuper b s}
  congr 1
  ext s
  constructor
  · rintro ⟨l,h⟩
    exact ⟨l.trans eq.symm,pred_three_forces_two n hn h (l.trans_le (cm.trans upper))⟩
  · rintro ⟨l,h⟩
    exact ⟨l.trans eq,restrict s h⟩

end OMA.A175809

namespace OMA.A175809
open OMA.S_oeis_a175809

private theorem change_run {w : List Bool} (u v : List Bool) {n m l : ℕ}
    (hm : n ≤ m+1) (hl : n ≤ l+1) (len : w.length ≤ n) (ne : w≠List.replicate n true)
    (h : w <:+: u++(List.replicate m true ++v)) : w <:+: u++(List.replicate l true ++v) := by
  rw [List.infix_append_iff_ne_nil] at h ⊢
  rcases h with a | b | ⟨x,y,hx,hy,e,ex,ey⟩
  · exact Or.inl a
  · right; left
    rw [List.infix_append_iff_ne_nil] at b ⊢
    rcases b with a | b | ⟨x,y,hx,hy,e,ex,ey⟩
    · left
      obtain ⟨_,eq⟩ := List.infix_replicate_iff.mp a
      have lt : w.length<n := by
        by_contra! hge
        exact ne ((le_antisymm len hge) ▸ eq)
      exact List.infix_replicate_iff.mpr ⟨by omega,eq⟩
    · exact Or.inr (Or.inl b)
    · have yl := List.length_pos_iff.mpr hy
      have xy : x.length + y.length = w.length := by simp [e]
      exact Or.inr (Or.inr ⟨x,y,hx,hy,e,List.suffix_replicate_iff.mpr
        ⟨by omega,(List.suffix_replicate_iff.mp ex).2⟩,ey⟩)
  · have xl := List.length_pos_iff.mpr hx
    have xy : x.length+y.length=w.length := by simp [e]
    have ym : y.length  ≤  (List.replicate m true).length := by simp; omega
    have yl : y.length  ≤  (List.replicate l true).length := by simp; omega
    have seg :=  List.prefix_iff_eq_take.mp ey
    rw [List.take_append_of_le_length ym] at seg
    have eq : y=List.replicate y.length true := by simpa [Nat.min_eq_left (by simpa using ym)] using seg
    right; right
    refine ⟨x,y,hx,hy,e,ex,?_⟩
    · exact (List.prefix_replicate_iff.mpr ⟨by simpa using yl,eq⟩).trans (List.prefix_append ..)

/-- Changing a homogeneous run of length n to length n−1, in either direction,
preserves every window of length at most n except the all-ones n-window. -/
theorem run_surgery {w : List Bool} (u v : List Bool) (n : ℕ) (len : w.length ≤ n)
    (ne : w≠List.replicate n true) :
    (w <:+: u++(List.replicate n true++v)) ↔ (w <:+: u++(List.replicate (n-1) true++v)) :=
  ⟨change_run u v (by omega) (by omega) len ne,change_run u v (by omega) (by omega) len ne⟩

theorem bin_injective : Function.Injective bin := by
  have decode (v : ℕ) : Nat.ofDigits 2 ((bin v).reverse.map Bool.toNat) = v := by
    rw [bin,←List.map_reverse,List.reverse_reverse,List.map_map]
    have eq : (List.map (Bool.toNat ∘ fun d => decide (d=1)) (Nat.digits 2 v)) = Nat.digits 2 v := by
      conv_rhs => rw [←List.map_id (Nat.digits 2 v)]
      apply List.map_congr_left
      intro d hd
      have lo := Nat.digits_lt_base (by decide : 1<2) hd
      interval_cases d <;> decide
    rw [eq,Nat.ofDigits_digits]
  intro u v h
  rw [←decode u,←decode v,h]

theorem bin_max (k : ℕ) : bin (2^(k+1)-1) = List.replicate (k+1) true := by
  have eq := wordValue_ones k
  rw [show 2^(k+1)-1 = wordValue (List.replicate k true) by omega,(word_spec _).2.2,List.replicate_succ]

theorem edit_super {k : ℕ} {u v : List Bool}
    (source : IsSuper (2^(k+1)-1) (u++(List.replicate (k+1) true++v))) :
    IsSuper (2^(k+1)-2) (u++(List.replicate k true++v)) := by
  intro i lo hi
  have big : 0<2^(k+1) := by positivity
  have il : i<2^(k+1) := by omega
  have len : (bin i).length ≤ k+1 := by
    simpa only [bin,List.length_map,List.length_reverse] using
      (Nat.digits_length_le_iff (k:=k+1) (by decide : 1<2) i).mpr il
  have ne : bin i ≠ List.replicate (k+1) true := by
    rw [←bin_max]
    apply bin_injective.ne
    omega
  exact (run_surgery u v (k+1) len ne).mp (source _ lo (by omega))

theorem pred_two_upper (k : ℕ) (upper : minLen (2^(k+1)-1) ≤ 2^(k+1)-1) :
    minLen (2^(k+1)-2) ≤ 2^(k+1)-2 := by
  obtain ⟨s,sl,hs⟩ := exists_shortest (2^(k+1)-1)
  have big : 1<2^(k+1) := by
    rw [pow_succ]
    have pos : 0<(2:ℕ)^k := by positivity
    omega
  have inc := hs (2^(k+1)-1) (by omega) le_rfl
  rw [bin_max] at inc
  obtain ⟨u,v,h⟩ := inc
  have hsu : IsSuper (2^(k+1)-1) (u++(List.replicate (k+1) true++v)) := by rwa [←List.append_assoc,h]
  have cut := edit_super hsu
  have le : minLen (2^(k+1)-2) ≤ (u++(List.replicate k true++v)).length := Nat.sInf_le ⟨_,rfl,cut⟩
  have lengths := congrArg List.length h
  simp only [List.length_append,List.length_replicate] at le lengths
  omega

end OMA.A175809

namespace OMA.A175809
open Finset OMA.S_oeis_a175809

theorem saturated_starts {k : ℕ} {C : Finset (List Bool)} {s : List Bool}
    (g : List Bool → List Bool) (lens : ∀ w ∈ C, w.length = k)
    (prefixes : ∀ w ∈ C, (g w).take k = w)
    (occ : ∀ w ∈ C, (true::g w) <:+: s)
    (total : (∑ w ∈ C, (1+zeros (g w))) = s.length) :
    ∃ start : List Bool → ℕ, Set.InjOn start C ∧
      (∀ w ∈ C, s[start w]? = some true ∧ (s.drop (start w)).take (k+1) = true::w ∧
        start w+(k+1) ≤ s.length ∧ (true::g w) <+: s.drop (start w)) ∧
      (∀ j, s[j]? = some true → ∃ w∈C, start w=j) := by
  classical
  have split (w) (hw : w ∈ C) : ∃ u v, s = u ++ (true::g w) ++ v := by
    obtain ⟨u,v,eq⟩ := occ w hw
    exact ⟨u,v,eq.symm⟩
  choose u v eq using split
  let f (w : List Bool) := if h : w ∈ C then (u w h).length else 0
  let d (w) := 1+zeros (g w)
  have info (w) (hw : w ∈ C) : s[f w]? = some true ∧
      (s.drop (f w)).take (k+1) = true::w ∧ f w+(k+1) ≤ s.length ∧
      (true::g w) <+: s.drop (f w) := by
    have en := congrArg List.length (prefixes w hw)
    simp only [List.length_take,lens w hw] at en
    have kg : k ≤ (g w).length := by omega
    rw [eq w hw]
    simp only [f,dif_pos hw,List.append_assoc,List.drop_left]
    refine ⟨by simp,?_,by simp; omega,List.prefix_append ..⟩
    simp [List.take_append_of_le_length kg,prefixes w hw]
  have inj : Set.InjOn f C := by
    intro w hw z hz h
    have e := (info w hw).2.1.symm.trans (h ▸ (info z hz).2.1)
    exact (List.cons.inj e).2
  refine ⟨f,inj,info,?_⟩
  have inner (w) (hw : w ∈ C) : ∀ j, f w<j → j<f w+d w → s[j]? = some false := by
    simpa only [f,dif_pos hw,d] using (occurrence_charge _ _ _ _ (eq w hw)).2.1
  have fits (w) (hw : w∈C) : f w+d w ≤ s.length := by
    simpa only [f,dif_pos hw,d] using (occurrence_charge _ _ _ _ (eq w hw)).2.2
  let I (w) := Ico (f w) (f w+d w)
  have dis : (C : Set (List Bool)).PairwiseDisjoint I := by
    intro w hw z hz ne
    apply disjoint_left.mpr
    intro j hj hj'
    have a := mem_Ico.mp hj
    have b := mem_Ico.mp hj'
    have fn : f w ≠ f z := fun eq => ne (inj hw hz eq)
    rcases lt_or_gt_of_ne fn with h|h
    · have zero := inner w hw (f z) h (by omega)
      simp [(info z hz).1] at zero
    · have zero := inner z hz (f w) h (by omega)
      simp [(info w hw).1] at zero
  have sub : C.biUnion I ⊆ range s.length := by
    intro j h
    obtain ⟨w,hw,hi⟩ := mem_biUnion.mp h
    exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le (fits w hw))
  have cover : C.biUnion I = range s.length := by
    apply eq_of_subset_of_card_le sub
    rw [card_range,card_biUnion dis,←total]
    simp [I,d]
  intro j hj
  have bound : j<s.length := by
    by_contra! invalid
    simp [List.getElem?_eq_none invalid] at hj
  have h := mem_range.mpr bound
  rw [←cover] at h
  obtain ⟨w,hw,hI⟩ := mem_biUnion.mp h
  have v := mem_Ico.mp hI
  refine ⟨w,hw,?_⟩
  by_contra diff
  have no := inner w hw j (lt_of_le_of_ne v.1 diff) v.2
  simp [hj] at no

theorem power_starts (k : ℕ) {s : List Bool} (hs : IsSuper (2^(k+1)) s) (hl : s.length=2^(k+1)) :
    ∃ start : List Bool → ℕ, Set.InjOn start (tails k) ∧
      (∀ w∈tails k, s[start w]?=some true ∧ (s.drop (start w)).take (k+1)=true::w ∧
        start w+(k+1) ≤ s.length) ∧
      (∀ i, s[i]?=some true → ∃ w∈tails k,start w=i) ∧
      (true::List.replicate (k+1) false) <+: s.drop (start (List.replicate k false)) := by
  classical
  let z := List.replicate k false
  let g := fun w : List Bool => if w=z then List.replicate (k+1) false else w
  have mem : z ∈ tails k := mem_tails.mpr (List.length_replicate ..)
  have normal := all_windows (k:=k) (s:=s) (fun v lo hi => hs v lo (by omega))
  have long : (true::List.replicate (k+1) false) <:+: s := by
    rw [← bin_two_pow]
    exact hs _ (Nat.one_le_pow _ _ (by decide)) le_rfl
  have total : (∑ w ∈ tails k, (1+zeros (g w))) = s.length := by
    rw [hl,←weight_tails,←add_sum_erase (tails k) _ mem,
      ←add_sum_erase (tails k) (fun w => 1+zeros w) mem]
    have rest : ∑ w ∈ (tails k).erase z, (1+zeros (g w)) =
        ∑ w ∈ (tails k).erase z, (1+zeros w) := sum_congr rfl (fun w hw => by simp [g,(mem_erase.mp hw).1])
    rw [rest]
    simp [g,z]
    omega
  obtain ⟨f,inj,h,surj⟩ := saturated_starts (k:=k) (C:=tails k) g (fun _ h => mem_tails.mp h)
    (by intro w hw; by_cases eq : w=z
        · subst w; simp [g,z]
        · simp [g,eq,←mem_tails.mp hw])
    (by intro w hw; by_cases eq : w=z
        · simpa [g,eq] using long
        · simpa [g,eq] using normal w hw) total
  exact ⟨f,inj,fun w hw => ⟨(h w hw).1,(h w hw).2.1,(h w hw).2.2.1⟩,surj,
    by simpa [g] using (h z mem).2.2.2⟩

end OMA.A175809

namespace OMA.A175809
open OMA.S_oeis_a175809

private def slice (b : ℕ → Bool) (i L : ℕ) : List Bool :=
  List.ofFn (n := L) fun j => b (i+j.val)

private theorem slice_in {b : ℕ → Bool} {s i j w : ℕ} (lo : i ≤ j) (hi : j+w ≤ i+s) :
    slice b j w <:+: slice b i s := by
  apply List.infix_iff_prefix_suffix.mpr
  refine ⟨(slice b i s).drop (j-i),List.prefix_iff_getElem.mpr ⟨?_,?_⟩,List.drop_suffix ..⟩
  · simp [slice]; omega
  · intro a ha
    simp only [slice,List.getElem_drop,List.getElem_ofFn]
    congr 1
    omega

private theorem short_repr : ∀ (m v : ℕ), 0 < v → v < 2^m →
    ∃ t : List Bool, t.length < m ∧ wordValue t = v := by
  intro m
  induction m with
  | zero => intro v hv he; simp at he; omega
  | succ m ih =>
    intro v hv he
    by_cases h : v=1
    · exact ⟨[],by simp, by subst v; decide⟩
    · rw [pow_succ] at he
      obtain ⟨t,lt,eq⟩ := ih (v/2) (by omega) (by omega)
      refine ⟨t++[decide (v%2=1)],by simp; omega,?_⟩
      rw [wordValue_snoc,eq]
      by_cases par : v%2=1 <;> simp [par] <;> omega

def cutWord {k : ℕ} (f : Equiv.Perm (Fin (k+1) → Bool)) : List Bool :=
  slice (fun i => (f^i) (fun _ => false) 0) (k+1) (2^(k+1))

theorem cutWord_length {k : ℕ} (f : Equiv.Perm (Fin (k+1) → Bool)) :
    (cutWord f).length = 2^(k+1) := by simp [cutWord,slice]

theorem cutWord_super {k : ℕ} (f : Equiv.Perm (Fin (k+1) → Bool))
    (shift : ∀ y (j : Fin k), f y j.castSucc = y j.succ)
    (cyc : f.IsCycleOn Set.univ) : IsSuper (2^(k+1)) (cutWord f) := by
  classical
  let z : Fin (k+1) → Bool := fun _ => false
  let N := 2^(k+1)
  let state := fun i : ℕ => (f^i) z
  let b := fun i : ℕ => state i 0
  have evolve (i : ℕ) : state (i+1) = f (state i) := by simp [state,pow_succ',Equiv.Perm.mul_apply]
  have walk (i h : ℕ) (j : Fin (k+1)) (fits : j.val+h<k+1) :
      state (i+h) j = state i ⟨j.val+h,fits⟩ := by
    induction h generalizing j with
    | zero => simp
    | succ h ih =>
      rw [←Nat.add_assoc,evolve]
      let q : Fin k := ⟨j.val,by omega⟩
      change f (state (i+h)) q.castSucc = _
      rw [shift]
      convert ih q.succ (by dsimp [q]; omega) using 2
      apply Fin.ext
      dsimp [q]
      omega
  have window (i t : ℕ) (ht : t<k+1) : b (i+t) = state i ⟨t,ht⟩ := by
    simpa [b] using walk i t 0 (by simpa using ht)
  have start (t : ℕ) (ht : t<k+1) : b t=false := by simpa [state,z] using window 0 t ht
  have hc : f.IsCycleOn (↑(Finset.univ : Finset (Fin (k+1) → Bool)) : Set _) := by simpa
  have card : (Finset.univ : Finset (Fin (k+1) → Bool)).card = N := by simp [N]
  have reset : state N=z := by rw [←card]; exact hc.pow_card_apply (Finset.mem_univ z)
  have endzero (t : ℕ) (ht : t<k+1) : b (N+t)=false := by rw [window _ _ ht,reset]
  have full (v : Fin (k+1) → Bool) (first : v 0=true) :
      List.ofFn v <:+: cutWord f := by
    obtain ⟨j,hj,hit⟩ := hc.exists_pow_eq (Finset.mem_univ z) (Finset.mem_univ v)
    rw [card] at hj
    change state j=v at hit
    have lo : k+1≤j := by
      by_contra! bad
      have hb := start j bad
      change state j 0 = false at hb
      rw [hit,first] at hb
      contradiction
    have sw : List.ofFn v = slice b j (k+1) := by
      apply List.ext_getElem (by simp [slice])
      intro t ht _
      simp only [List.getElem_ofFn,slice]
      rw [window _ _ (by simpa using ht),hit]
    rw [sw]
    exact slice_in lo (by omega : j+(k+1)≤(k+1)+N)
  have big : k+1 < N := Nat.lt_two_pow_self
  have lastbit : b (N-1)=true := by
    by_contra! h
    have hv : state (N-1)=z := by
      funext j
      by_cases hj : j.val=0
      · have e : j=0 := Fin.ext hj
        subst j
        simpa [b,z] using h
      · let i : Fin k := ⟨j.val-1,by omega⟩
        have e : i.succ=j := Fin.ext (by dsimp [i]; omega)
        rw [←e,←shift (state (N-1)) i,←evolve,show N-1+1=N by omega,reset]
    have dv := (hc.pow_apply_eq (Finset.mem_univ z)).mp hv
    rw [card] at dv
    have := Nat.le_of_dvd (show 0<N-1 by omega) dv
    omega
  intro v hv up
  by_cases eq : v=N
  · subst v
    rw [bin_two_pow]
    have last : true::List.replicate (k+1) false = slice b (N-1) (k+2) := by
      apply List.ext_getElem (by simp [slice])
      intro i hi _
      cases i with
      | zero => simpa [slice] using lastbit.symm
      | succ i =>
        have ib : i<k+1 := by simpa using hi
        simp only [List.getElem_cons_succ,List.getElem_replicate,slice,List.getElem_ofFn]
        rw [show N-1+(i+1)=N+i by omega,endzero i ib]
    rw [last]
    exact slice_in (by omega) (by omega : N-1+(k+2)≤(k+1)+N)
  · obtain ⟨t,lt,rfl⟩ := short_repr (k+1) v hv (lt_of_le_of_ne up eq)
    rw [(word_spec t).2.2]
    let w := true::t
    let g : Fin (k+1) → Bool := fun i => w[i.val]?.getD false
    have pre : w <+: List.ofFn g := List.prefix_iff_getElem.mpr ⟨by simp [w]; omega,by
      intro i hi
      rw [List.getElem_ofFn]; simp only [g,List.getElem?_eq_getElem hi,Option.getD_some]⟩
    exact pre.isInfix.trans (full g (by simp [g,w]))

theorem minLen_power_eq_of_cycle {k : ℕ} (f : Equiv.Perm (Fin (k+1) → Bool))
    (shift : ∀ y (j : Fin k), f y j.castSucc = y j.succ) (cyc : f.IsCycleOn Set.univ) :
    minLen (2^(k+1)) = 2^(k+1) := by
  apply le_antisymm _ (minLen_power_lb _ (by omega))
  exact Nat.sInf_le ⟨cutWord f,cutWord_length f,cutWord_super f shift cyc⟩

end OMA.A175809

namespace OMA.A175809

open Equiv Equiv.Perm

/-- Exchanging the successors of points on distinct cycles joins the two cycles. -/
private theorem swap_connects {V : Type*} [Finite V] [DecidableEq V] (f : Perm V) (a b : V)
    (apart : ¬ f.SameCycle a b) : (f * Equiv.swap a b).SameCycle a b := by
  let g := f * Equiv.swap a b
  change g.SameCycle a b
  by_contra sep
  have walk (n : ℕ) : g.SameCycle b ((f^n) (f a)) := by
    induction n with
    | zero =>
      have w : g.SameCycle b (g b) := sameCycle_apply_right.mpr SameCycle.rfl
      simpa [g] using w
    | succ n ih =>
      let x := (f^n) (f a)
      have xa : x ≠ a := by
        intro h
        exact sep (show g.SameCycle b a from h ▸ ih).symm
      have old : f.SameCycle a x :=
        sameCycle_pow_right.mpr (sameCycle_apply_right.mpr SameCycle.rfl)
      have xb : x ≠ b := fun h => apart (h ▸ old)
      have edge : g x = f x := by simp [g,Equiv.swap_apply_of_ne_of_ne xa xb]
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact edge ▸ (sameCycle_apply_right.mpr ih : g.SameCycle b (g x))
  obtain ⟨k,hk⟩ := (sameCycle_apply_left.mpr (SameCycle.rfl : f.SameCycle a a)).exists_nat_pow_eq
  exact sep (hk ▸ walk k : g.SameCycle b a).symm

private theorem swap_preserves {V : Type*} [Finite V] [DecidableEq V] (f : Perm V) (a b : V)
    (apart : ¬ f.SameCycle a b) {x y : V} (h : f.SameCycle x y) :
    (f * Equiv.swap a b).SameCycle x y := by
  let g := f * Equiv.swap a b
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  change g.SameCycle x ((f^k) x)
  clear h
  induction k with
  | zero => simp [SameCycle.rfl]
  | succ k ih =>
    let z := (f^k) x
    have linked : g.SameCycle z (Equiv.swap a b z) := by
      by_cases za : z=a
      · simpa [za] using swap_connects f a b apart
      by_cases zb : z=b
      · simpa [zb] using (swap_connects f a b apart).symm
      simp [Equiv.swap_apply_of_ne_of_ne za zb, SameCycle.rfl]
    have eq : g (Equiv.swap a b z) = f z := by simp [g]
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact eq ▸ (sameCycle_apply_right.mpr (ih.trans linked) :
      g.SameCycle x (g (Equiv.swap a b z)))


/-- A matching of arrivals to departures in a connected finite balanced graph
can be chosen to be a single tour of its edges. -/
theorem connected_matching {V K : Type*} [Fintype V] (src dst : V → K) (o : V)
    (init : ∃ f : Perm V, ∀ x, src (f x) = dst x)
    (reach : ∀ S : V → Prop, S o → (∀ x y, S x → src y = dst x → S y) → ∀ y, S y) :
    ∃ f : Perm V, (∀ x, src (f x) = dst x) ∧ f.IsCycleOn Set.univ := by
  classical
  let admissible := Finset.univ.filter (fun f : Perm V => ∀ x, src (f x) = dst x)
  let orbit (f : Perm V) := Finset.univ.filter (f.SameCycle o)
  obtain ⟨f₀,h₀⟩ := init
  have hi : admissible.Nonempty := ⟨f₀, by simpa [admissible] using h₀⟩
  obtain ⟨f,hf,maximal⟩ := Finset.exists_max_image admissible (fun f => (orbit f).card) hi
  have valid : ∀ x, src (f x) = dst x := by simpa [admissible] using hf
  have all : ∀ y, f.SameCycle o y := by
    apply reach _ SameCycle.rfl
    intro a y ha edge
    let b := f.symm y
    have fb : f b = y := f.apply_symm_apply _
    have ab : dst a = dst b := edge.symm.trans (fb ▸ valid b)
    by_contra h
    have apart : ¬ f.SameCycle a b := by
      intro q
      exact h (fb ▸ (sameCycle_apply_right.mpr (ha.trans q) : f.SameCycle o (f b)))
    let g := f * Equiv.swap a b
    have hg : g ∈ admissible := by
      simp only [admissible, Finset.mem_filter,Finset.mem_univ,true_and]
      intro z
      by_cases za : z = a
      · simpa [g,za,ab] using valid b
      by_cases zb : z = b
      · simpa [g,zb,ab] using valid a
      simpa [g, Equiv.swap_apply_of_ne_of_ne za zb] using valid z
    have sub : orbit f ⊆ orbit g := by
      intro z hz
      simp only [orbit,Finset.mem_filter,Finset.mem_univ,true_and] at hz ⊢
      exact swap_preserves f a b apart hz
    have hb : g.SameCycle o b := (swap_preserves f a b apart ha).trans (swap_connects f a b apart)
    have strict : orbit f ⊂ orbit g := by
      refine lt_of_le_of_ne sub ?_
      intro eq
      have mem : b ∈ orbit g := by simpa [orbit] using hb
      rw [←eq] at mem
      have old : f.SameCycle o b := by simpa [orbit] using mem
      exact apart (ha.symm.trans old)
    exact (Finset.card_lt_card strict).not_ge (maximal g hg)
  exact ⟨f,valid,Set.bijOn_univ.mpr f.bijective,fun x _ y _ => (all x).symm.trans (all y)⟩

/-- A cyclic ordering of all length n+1 binary words, whose next word is
formed by dropping the first bit and appending one bit. -/
theorem shift_cycle (n : ℕ) :
    ∃ f : Perm (Fin (n+1) → Bool),
      (∀ x (i : Fin n), f x i.castSucc = x i.succ) ∧ f.IsCycleOn Set.univ := by
  let src (x : Fin (n+1) → Bool) (i : Fin n) := x i.castSucc
  let dst (x : Fin (n+1) → Bool) (i : Fin n) := x i.succ
  let zero : Fin (n+1) → Bool := fun _ => false
  obtain ⟨f,hf,hcycle⟩ := connected_matching src dst zero (by
    let r := Equiv.arrowCongr (finRotate (n+1)).symm (Equiv.refl Bool)
    refine ⟨r,?_⟩
    intro x
    funext i
    change x (finRotate (n+1) i.castSucc) = x i.succ
    exact congrArg x (finRotate_of_lt i.isLt)) (by
    intro S hzero next y
    let w (k : ℕ) (i : Fin (n+1)) : Bool :=
      if i.val+k < n+1 then false else y ⟨(i.val+k)%(n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
    have wzero : w 0 = zero := by funext i; simp only [w,zero,Nat.add_zero,if_pos i.isLt]
    have inc (k : ℕ) : src (w (k+1)) = dst (w k) := by
      funext i
      simp only [src,dst,w,Fin.val_castSucc,Fin.val_succ,show (i:ℕ)+1+k=i+(k+1) by omega]
    have inS (k : ℕ) : S (w k) := by
      induction k with
      | zero => rwa [wzero]
      | succ k ih => exact next _ _ ih (inc k)
    have wy : w (n+1) = y := by
      funext i
      simp only [w,if_neg (show ¬ (i:ℕ)+(n+1)<n+1 by omega),Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
    exact wy ▸ inS (n+1))
  exact ⟨f,fun x i => congrFun (hf x) i,hcycle⟩

end OMA.A175809

namespace OMA.A175809

def cycWindow {N : ℕ} (b : ZMod N → Bool) (m : ℕ) (i : ZMod N) : Fin m → Bool :=
  fun t => b (i+(t.val:ZMod N))

private def hits {N : ℕ} [NeZero N] (b : ZMod N → Bool) {m : ℕ} (w : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i => cycWindow b m i = w).card

private theorem balance {N k : ℕ} [NeZero N] (b : ZMod N → Bool) (u : Fin k → Bool) :
    hits b (Fin.cons false u) + hits b (Fin.cons true u) =
    hits b (Fin.snoc u false) + hits b (Fin.snoc u true) := by
  classical
  let left := fun i : ZMod N => cycWindow b k (i+1)=u
  let right := fun i : ZMod N => cycWindow b k i=u
  have l (i : ZMod N) (bit : Bool) : cycWindow b (k+1) i = Fin.cons bit u ↔ left i ∧ b i=bit := by
    constructor
    · intro eq
      constructor
      · funext j
        simpa [cycWindow,add_assoc,add_comm,add_left_comm] using congrFun eq j.succ
      · simpa [cycWindow] using congrFun eq 0
    · rintro ⟨h,hb⟩
      funext j
      refine Fin.cases (by simpa [cycWindow] using hb) (fun t => ?_) j
      simpa [left,cycWindow,add_assoc,add_comm,add_left_comm] using congrFun h t
  have r (i : ZMod N) (bit : Bool) : cycWindow b (k+1) i = Fin.snoc u bit ↔ right i ∧ b (i+k)=bit := by
    constructor
    · intro eq
      exact ⟨funext fun j => by simpa [cycWindow] using congrFun eq j.castSucc,
        by simpa [cycWindow] using congrFun eq (Fin.last k)⟩
    · rintro ⟨h,hb⟩
      funext j
      refine Fin.lastCases (by simpa [cycWindow] using hb) (fun t => ?_) j
      simpa [cycWindow] using congrFun h t
  have split (P : ZMod N → Prop) [DecidablePred P] (mark : ZMod N → Bool) :
      (Finset.univ.filter fun i => P i ∧ mark i=false).card +
      (Finset.univ.filter fun i => P i ∧ mark i=true).card = (Finset.univ.filter P).card := by
    rw [←Finset.card_union_of_disjoint]
    · congr 1; ext i; cases eq : mark i <;> simp [eq]
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
      simp_all
  have mid : (Finset.univ.filter left).card = (Finset.univ.filter right).card := by
    apply Finset.card_bij' (fun (i : ZMod N) _ => i+1) (fun (i : ZMod N) _ => i-1)
    · simp [left,right]
    · simp [left,right]
    · simp
    · simp
  have all := (split left b).trans (mid.trans (split right (fun i => b (i+k))).symm)
  unfold hits
  convert all using 2 <;> congr 1 <;> ext i <;> simp [l,r]

theorem complete_windows {N k : ℕ} [NeZero N] (b : ZMod N → Bool) (sz : N=2^(k+1))
    (one : ∀ u : Fin k → Bool, ∃! i, cycWindow b (k+1) i = Fin.cons true u)
    (zero : ∃ i, cycWindow b (k+1) i = fun _ => false) :
    Function.Bijective (cycWindow b (k+1)) := by
  classical
  have start (u : Fin k → Bool) : hits b (Fin.cons true u)=1 := by
    obtain ⟨i,hi,huniq⟩ := one u
    exact Finset.card_eq_one.mpr ⟨i,Finset.ext fun j => by
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun h => huniq j h,fun e => e ▸ hi⟩⟩
  have nonzero (j : ℕ) (hj : j<k+1) (w : Fin (k+1) → Bool) (hw : w ⟨j,hj⟩=true) : hits b w=1 := by
    induction j generalizing w with
    | zero => simpa [←hw] using start (Fin.tail w)
    | succ j ih =>
      cases head : w 0 with
      | true => simpa [←head] using start (Fin.tail w)
      | false =>
        have advance (a : Bool) : hits b (Fin.snoc (Fin.tail w) a)=1 := ih (by omega) (Fin.snoc (Fin.tail w) a) (by
          have h : j<k := by omega
          let i : Fin k := ⟨j,h⟩
          change (Fin.snoc (α := fun _ : Fin (k+1) => Bool) (Fin.tail w) a) i.castSucc = true
          rw [Fin.snoc_castSucc]; exact hw)
        have e := balance b (Fin.tail w)
        have a := advance false
        have z := advance true
        rw [start, a,z,←head,Fin.cons_self_tail] at e
        omega
  have sur : Function.Surjective (cycWindow b (k+1)) := by
    intro w
    by_cases hz : w = fun _ => false
    · rwa [hz]
    · obtain ⟨i,hi⟩ : ∃ i, w i=true := by
        by_contra! no
        exact hz (funext fun i => by simpa using no i)
      have h := nonzero i.val i.isLt w hi
      obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<(Finset.univ.filter fun j => cycWindow b (k+1) j=w).card by change 0 < hits b w; omega)
      exact ⟨j,(Finset.mem_filter.mp hj).2⟩
  exact (Fintype.bijective_iff_surjective_and_card _).2 ⟨sur,by simp [sz]⟩

end OMA.A175809

namespace OMA.A175809
open OMA.S_oeis_a175809

def wordBit (s : List Bool) {N : ℕ} (i : ZMod N) : Bool := s[i.val]?.getD false

theorem decode_super {k : ℕ} {s : List Bool} (hs : IsSuper (2^(k+1)) s)
    (hl : s.length=2^(k+1)) :
    let N := 2^(k+1)
    let W := cycWindow (N:=N) (wordBit s) (k+1)
    Function.Bijective W ∧ W ((N-(k+1) : ℕ) : ZMod N) = fun _ => false := by
  classical
  let N := 2^(k+1)
  let W := cycWindow (N:=N) (wordBit s) (k+1)
  change Function.Bijective W ∧ W ((N-(k+1) : ℕ) : ZMod N) = fun _ => false
  have hlen : s.length=N := hl
  have big : k+1<N := Nat.lt_two_pow_self
  obtain ⟨start,inj,info,cover,special⟩ := power_starts k hs hl
  let root := fun u : Fin k → Bool => start (List.ofFn u)
  have dec (u : Fin k → Bool) : W (root u) = Fin.cons true u := by
    have h := info (List.ofFn u) (mem_tails.mpr (by simp))
    have room : root u+(k+1)≤N := hlen ▸ h.2.2
    apply List.ofFn_injective
    rw [List.ofFn_cons]
    rw [←h.2.1]
    apply List.ext_getElem (by simp [root] at room; simp; omega)
    intro j hj _
    have hj' : j<k+1 := by simpa using hj
    have inside : root u+j<N := by omega
    simp only [List.getElem_ofFn,W,cycWindow,wordBit,←Nat.cast_add,ZMod.val_natCast_of_lt inside,
      List.getElem_take,List.getElem_drop]
    simp only [List.getElem?_eq_getElem (by omega : root u+j<s.length), Option.getD_some,root]
  have chosen (i : ℕ) (hi : s[i]?=some true) : ∃ u : Fin k → Bool, root u=i := by
    obtain ⟨w,hw,eq⟩ := cover i hi
    have len := mem_tails.mp hw
    let u : Fin k → Bool := fun j => w[j.val]'(by omega)
    have ww : List.ofFn u=w := List.ext_getElem (by simp [len]) (by intros; simp [u])
    exact ⟨u,by simpa [root,ww] using eq⟩
  have bound (i : ℕ) (hi : s[i]?=some true) : i+(k+1)≤N := by
    obtain ⟨u,rfl⟩ := chosen i hi
    exact hlen ▸ (info _ (mem_tails.mpr (by simp : (List.ofFn u).length=k))).2.2
  have read (j d : ℕ) (hd : d<k+1) (h : j+d<N) :
      W (j : ZMod N) ⟨d,hd⟩ = s[j+d]?.getD false := by
    simp only [W,cycWindow,wordBit,←Nat.cast_add,ZMod.val_natCast_of_lt h]
  have last : W ((N-(k+1) : ℕ) : ZMod N) = fun _ => false := by
    funext d
    rw [read _ _ _ (by omega)]
    by_contra! ht
    have x : s[N-(k+1)+d.val]?=some true := by
      cases h : s[N-(k+1)+d.val]? with
      | none => simp [h] at ht
      | some b => cases b <;> simp_all
    have h0 := bound _ x
    have zero : d.val=0 := by omega
    obtain ⟨u,hu⟩ := chosen _ x
    have rpos : root u = N-(k+1) := by omega
    have uz : u = fun _ => false := by
      funext q
      have step := congrFun (dec u) q.succ
      rw [read _ _ _ (by omega)] at step
      simp only [Fin.cons_succ] at step
      cases eq : u q with
      | false => rfl
      | true =>
        have sx : s[root u+q.succ.val]?=some true := by
          cases hh : s[root u+q.succ.val]? with
          | none => simp only [Fin.val_succ] at hh; simp [hh,eq] at step
          | some b => cases b <;> simp_all
        have impossible := bound _ sx
        have qv : q.succ.val=q.val+1 := rfl
        omega
    have sp := special.length_le
    simp only [List.length_cons,List.length_replicate,List.length_drop] at sp
    have ru : root u=start (List.replicate k false) := by simp [root,uz]
    omega
  refine ⟨complete_windows (wordBit s) rfl ?_ ⟨_,last⟩,last⟩
  intro u
  refine ⟨(root u : ZMod N),dec u,?_⟩
  intro j eq
  have hj := congrFun eq 0
  simp only [cycWindow,wordBit,Fin.val_zero,Nat.cast_zero,add_zero,Fin.cons_zero] at hj
  have x : s[j.val]?=some true := by
    cases e : s[j.val]? with
    | none => simp [e] at hj
    | some b => cases b <;> simp_all
  obtain ⟨v,hv⟩ := chosen _ x
  have cast : (root v : ZMod N)=j := by rw [hv,ZMod.natCast_zmod_val]
  have same := (dec v).symm.trans ((congrArg W cast).trans eq)
  have vu : v=u := funext fun q => by simpa using congrFun same q.succ
  exact vu ▸ cast.symm

end OMA.A175809

namespace OMA.A175809
open OMA.S_oeis_a175809 Equiv Equiv.Perm

private theorem cutWord_read {k : ℕ} (f : Perm (Fin (k+1) → Bool))
    (shift : ∀ x (i : Fin k), f x i.castSucc = x i.succ) (cyc : f.IsCycleOn Set.univ)
    (a : ℕ) :
    cycWindow (N:=2^(k+1)) (wordBit (cutWord f)) (k+1) a =
      (f^(k+1+a)) (fun _ => false) := by
  classical
  let N := 2^(k+1)
  let z : Fin (k+1) → Bool := fun _ => false
  have hc : f.IsCycleOn (↑(Finset.univ : Finset (Fin (k+1) → Bool)) : Set _) := by simpa
  have card : (Finset.univ : Finset (Fin (k+1) → Bool)).card = N := by simp [N]
  have periodic (v : ℕ) : (f^(k+1+v%N)) z = (f^(k+1+v)) z := by
    apply (hc.pow_apply_eq_pow_apply (Finset.mem_univ z)).mpr
    rw [card]
    exact (Nat.mod_modEq v N).add_left _
  have read (v : ℕ) : wordBit (cutWord f) (v : ZMod N) = (f^(k+1+v)) z 0 := by
    have hv : v%N<N := Nat.mod_lt _ (by dsimp [N]; positivity)
    change ((List.ofFn (n:=N) fun j => (f^(k+1+j.val)) z 0)[(v : ZMod N).val]?).getD false = _
    rw [ZMod.val_natCast,List.getElem?_eq_getElem (by simpa using hv)]
    simp only [List.getElem_ofFn,
      Option.getD_some]
    exact congrFun (periodic v) 0
  have walk (j h : ℕ) (i : Fin (k+1)) (fits : i.val+h<k+1) :
      (f^(j+h)) z i = (f^j) z ⟨i.val+h,fits⟩ := by
    induction h generalizing i with
    | zero => simp
    | succ h ih =>
      rw [←Nat.add_assoc,pow_succ',Equiv.Perm.mul_apply]
      let q : Fin k := ⟨i.val,by omega⟩
      change f ((f^(j+h)) z) q.castSucc = _
      rw [shift]
      simpa only [q,Fin.val_succ,Nat.add_right_comm _ 1 h,Nat.add_assoc] using ih q.succ (by dsimp [q]; omega)
  funext i
  change wordBit (cutWord f) ((a:ZMod N) + (i.val:ZMod N)) = _
  rw [←Nat.cast_add,read,←Nat.add_assoc]
  simpa only [Fin.val_zero,zero_add] using walk (k+1+a) i.val 0 (by simpa using i.isLt)

/-- The normalized list identifies both the orbit and the successor at
every state, so distinct one-cycle shift permutations have distinct cuts. -/
theorem cutWord_injective {k : ℕ} {f g : Perm (Fin (k+1) → Bool)}
    (fs : ∀ x (i : Fin k), f x i.castSucc = x i.succ) (fc : f.IsCycleOn Set.univ)
    (gs : ∀ x (i : Fin k), g x i.castSucc = x i.succ) (gc : g.IsCycleOn Set.univ)
    (eq : cutWord f = cutWord g) : f = g := by
  let z : Fin (k+1) → Bool := fun _ => false
  have states (a : ℕ) : (f^(k+1+a)) z = (g^(k+1+a)) z := by
    rw [←cutWord_read f fs fc a,eq,cutWord_read g gs gc a]
  ext x : 1
  obtain ⟨j,hj⟩ := (fc.2 (Set.mem_univ ((f^(k+1)) z)) (Set.mem_univ x)).exists_nat_pow_eq
  have hit : (f^(k+1+j)) z = x := by simpa [add_comm (k+1) j,pow_add] using hj
  rw [←hit]
  have both := states (j+1)
  rw [←Nat.add_assoc,pow_succ',pow_succ' g,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,←states j] at both
  exact both

/-- Transferring cyclic successor through the bijection of windows supplies
a tour. The position of the all-zero window fixes its cut exactly. -/
theorem cutWord_exists {k : ℕ} {s : List Bool} (hs : IsSuper (2^(k+1)) s)
    (hl : s.length=2^(k+1)) :
    ∃ f : Perm (Fin (k+1) → Bool),
      (∀ x (i : Fin k), f x i.castSucc = x i.succ) ∧ f.IsCycleOn Set.univ ∧ cutWord f=s := by
  classical
  let N := 2^(k+1)
  let W := cycWindow (N:=N) (wordBit s) (k+1)
  let z : Fin (k+1) → Bool := fun _ => false
  obtain ⟨bij,zero⟩ := decode_super hs hl
  change W ((N-(k+1) : ℕ) : ZMod N) = z at zero
  let e : ZMod N ≃ (Fin (k+1) → Bool) := Equiv.ofBijective W bij
  let f : Perm (Fin (k+1) → Bool) := (e.symm.trans (Equiv.addRight 1)).trans e
  have next (a : ZMod N) : f (W a) = W (a+1) := by
    change e (e.symm (e a) + 1) = _
    rw [e.symm_apply_apply]
    rfl
  have power (a : ZMod N) (j : ℕ) : (f^j) (W a) = W (a+j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,next,Nat.cast_succ,add_assoc]
  refine ⟨f,?_,?_,?_⟩
  · intro x i
    obtain ⟨a,rfl⟩ := bij.2 x
    rw [next]
    simp [W,cycWindow,add_comm,add_left_comm]
  · refine ⟨Set.bijOn_univ.mpr f.bijective, ?_⟩
    intro x _ y _
    obtain ⟨a,rfl⟩ := bij.2 x
    obtain ⟨b,rfl⟩ := bij.2 y
    have eq : (f^((b-a).val)) (W a) = W b := by
      rw [power,ZMod.natCast_zmod_val,add_sub_cancel]
    change f.SameCycle (W a) (W b)
    rw [←eq]
    exact sameCycle_pow_right.mpr SameCycle.rfl
  · apply List.ext_getElem (by rw [cutWord_length,hl])
    intro j hj _
    have fit : j<N := by simpa only [cutWord_length] using hj
    change (List.ofFn (n:=N) fun i => (f^(k+1+i.val)) z 0)[j] = _
    simp only [List.getElem_ofFn,←zero,power]
    have a : k+1 ≤ N := Nat.lt_two_pow_self.le
    have eq : ((N-(k+1) : ℕ):ZMod N)+((k+1+j : ℕ):ZMod N) = j := by
      rw [←Nat.cast_add,show N-(k+1)+(k+1+j)=N+j by omega,Nat.cast_add,ZMod.natCast_self,zero_add]
    rw [eq]
    simp [W,cycWindow,wordBit,ZMod.val_natCast_of_lt fit,List.getElem?_eq_getElem (by omega : j<s.length)]

end OMA.A175809

namespace OMA.A175809
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A border of width one turns a rank-one change into a single moving row. -/
private def border (A : Matrix ι ι ℚ) (u v : ι → ℚ) (t : ℚ) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℚ :=
  Matrix.fromBlocks 1 (Matrix.replicateRow Unit (t • v)) (-(Matrix.replicateCol Unit u)) A

private theorem border_det (A : Matrix ι ι ℚ) (u v : ι → ℚ) (t : ℚ) :
    (border A u v t).det = (A + t • Matrix.vecMulVec u v).det := by
  rw [border, Matrix.det_fromBlocks_one₁₁]
  congr 1
  ext i j
  simp [Matrix.mul_apply,Matrix.vecMulVec_apply]

theorem det_rank_one_midpoint (A : Matrix ι ι ℚ) (u v : ι → ℚ) :
    A.det + (A + Matrix.vecMulVec u v).det =
      2 * (A + (1/2:ℚ) • Matrix.vecMulVec u v).det := by
  let B := border A u v
  let j : Unit ⊕ ι := Sum.inl ()
  have replace (t : ℚ) : (B 0).updateRow j (B t j) = B t := by
    ext (i|i) k
    · cases i
      simp [j]
    · cases k <;> simp [j,B,border,Matrix.updateRow,Function.update]
  have rows : B 0 j + B 1 j = (2:ℚ) • B (1/2) j := by
    funext k
    cases k with
    | inl k => cases k; norm_num [B,j,border]
    | inr k => simp [B,j,border]
  have key := Matrix.det_updateRow_add (B 0) j (B 0 j) (B 1 j)
  rw [rows, Matrix.det_updateRow_smul, replace, replace, replace] at key
  simpa only [B,border_det,zero_smul,one_smul,add_zero] using key.symm

/-- Each switch is chosen independently by membership in a subset of J.
The sum of the determinants equals the number of choices times the
determinant of the mean matrix, even when the matrices are singular. -/
theorem det_switch_sum {κ : Type*} [DecidableEq κ] (J : Finset κ)
    (A : Matrix ι ι ℚ) (u v : κ → ι → ℚ) :
    (∑ S ∈ J.powerset, (A + ∑ i ∈ S, Matrix.vecMulVec (u i) (v i)).det) =
      (2:ℚ)^J.card * (A + (1/2:ℚ) • ∑ i ∈ J, Matrix.vecMulVec (u i) (v i)).det := by
  induction J using Finset.induction_on generalizing A with
  | empty => simp
  | @insert i J hi ih =>
    let D := fun a => Matrix.vecMulVec (u a) (v a)
    change (∑ S ∈ (insert i J).powerset, (A+∑ a ∈ S, D a).det) =
      (2:ℚ)^(insert i J).card * (A+(1/2:ℚ) • ∑ a ∈ insert i J, D a).det
    rw [Finset.sum_powerset_insert hi,Finset.card_insert_of_notMem hi,Finset.sum_insert hi]
    have next : (∑ S ∈ J.powerset, (A + ∑ a ∈ insert i S, D a).det) =
        ∑ S ∈ J.powerset, (A + D i + ∑ a ∈ S, D a).det := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.sum_insert (fun h => hi (Finset.mem_powerset.mp hS h)),add_assoc]
    rw [next,ih,ih,←mul_add]
    have mid := det_rank_one_midpoint (A+(1/2:ℚ) • ∑ a ∈ J,D a) (u i) (v i)
    change _ + ((A+_)+D i).det = _ at mid
    rw [show A+D i+(1/2:ℚ) • ∑ a ∈ J,D a = (A+(1/2:ℚ) • ∑ a ∈ J,D a)+D i by abel,
      mid,smul_add,pow_succ]
    rw [←mul_assoc]
    congr 2
    change A + _ + (1/2:ℚ) • D i = A + _
    abel

end OMA.A175809

namespace OMA.A175809
open Equiv Equiv.Perm Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Identity minus the outgoing permutation matrix, with the root row
replaced by the unit row at the root. -/
def rootedMatrix (f : Perm X) (r : X) : Matrix X X ℚ := fun i j =>
  (if i=j then 1 else 0) - (if i ≠ r ∧ f i=j then 1 else 0)

def rootedDet (f : Perm X) (r : X) : ℚ := (rootedMatrix f r).det

noncomputable section
open scoped Classical

private theorem rooted_mulVec (f : Perm X) (r : X) (v : X → ℚ) (i : X) :
    (rootedMatrix f r *ᵥ v) i = v i - (if i=r then 0 else v (f i)) := by
  classical
  by_cases hi : i=r
  · simp [Matrix.mulVec, dotProduct,rootedMatrix,hi,ite_mul]
  · simp [Matrix.mulVec, dotProduct,rootedMatrix,hi,sub_mul,Finset.sum_sub_distrib,ite_mul]

/-- A permutation term choosing only nonzero entries in the Leibniz
expansion cannot move any point: moved points are closed under f and
exclude r, whereas f is transitive. -/
private theorem only_identity (f τ : Perm X) (r : X) (cycle : f.IsCycleOn Set.univ)
    (nz : ∀ i, rootedMatrix f r i (τ i) ≠ 0) : τ = 1 := by
  have root : τ r = r := by
    by_contra h
    exact nz r (by simp [rootedMatrix, Ne.symm h])
  have closed (i : X) (moved : τ i ≠ i) : τ (f i) ≠ f i := by
    have follower : τ i = f i := by
      by_contra bad
      exact nz i (by simp [rootedMatrix,Ne.symm moved,Ne.symm bad])
    intro fixed
    have eq : τ (f i) = τ i := by rw [fixed,follower]
    exact moved (follower.trans (τ.injective eq))
  ext x
  change τ x = x
  by_contra moved
  obtain ⟨k,hk⟩ := (cycle.2 (Set.mem_univ x) (Set.mem_univ r)).exists_nat_pow_eq
  have nofix (j : ℕ) : τ ((f^j) x) ≠ (f^j) x := by
    induction j with
    | zero => simpa using moved
    | succ j ih => simpa [pow_succ',Equiv.Perm.mul_apply] using closed _ ih
  exact (hk ▸ nofix k : τ r ≠ r) root

theorem rootedDet_eq (f : Perm X) (r : X) :
    rootedDet f r = if f.IsCycleOn Set.univ then 1 else 0 := by
  classical
  by_cases cycle : f.IsCycleOn Set.univ
  · rw [if_pos cycle]
    unfold rootedDet
    rw [← Matrix.det_transpose, Matrix.det_apply]
    rw [Finset.sum_eq_single (1 : Perm X)]
    · have diag (i : X) : rootedMatrix f r i i = 1 := by
        by_cases hi : i=r
        · simp [rootedMatrix,hi]
        · have hf : f i ≠ i := by
            intro h
            exact hi ((cycle.2 (Set.mem_univ i) (Set.mem_univ r)).eq_of_left h)
          simp [rootedMatrix, hi,hf]
      simp [Matrix.transpose_apply,diag]
    · intro τ _ hτ
      have h : ∃ i, rootedMatrix f r i (τ i) = 0 := by
        by_contra! all
        exact hτ (only_identity f τ r cycle all)
      obtain ⟨i,hi⟩ := h
      have prod : (∏ j, rootedMatrix f r j (τ j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi
      simp [Matrix.transpose_apply,prod]
    · simp
  · rw [if_neg cycle]
    have miss : ∃ x, ¬f.SameCycle r x := by
      by_contra! cover
      exact cycle ⟨Set.bijOn_univ.mpr f.bijective,fun x _ y _ => (cover x).symm.trans (cover y)⟩
    obtain ⟨s,hs⟩ := miss
    let v (i : X) : ℚ := if f.SameCycle r i then 0 else 1
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v,?_,?_⟩
    · intro zero
      have := congrFun zero s
      simp [v,hs] at this
    · funext i
      rw [rooted_mulVec]
      by_cases hi : i=r
      · simp [v,hi,SameCycle.rfl]
      · simp [hi,v,sameCycle_apply_right]

end
end OMA.A175809

namespace OMA.A175809
open Matrix

def meanMatrix (X : Type*) [Fintype X] : Matrix X X ℚ :=
  fun _ _ => (Fintype.card X : ℚ)⁻¹

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem adj_mean_diag (r : X) :
    ((1 : Matrix X X ℚ) - meanMatrix X).adjugate r r = (Fintype.card X : ℚ)⁻¹ := by
  classical
  have : Nonempty X := ⟨r⟩
  have hN : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let d := (Fintype.card X : ℚ)⁻¹
  let u (i : X) := (if i=r then d else 0) - d
  let v (_ : X) := (1 : ℚ)
  have rep : ((1 : Matrix X X ℚ)-meanMatrix X).updateRow r (Pi.single r 1) =
      1 + replicateCol Unit u * replicateRow Unit v := by
    ext i j
    by_cases h : i = r
    · subst i
      simp [Matrix.updateRow_self, Matrix.mul_apply,Matrix.one_apply,v,u,
        Pi.single_apply, eq_comm]
    · simp [Matrix.mul_apply,Matrix.one_apply,v,u,h,
        meanMatrix,d,sub_eq_add_neg]
  rw [Matrix.adjugate_apply,rep,Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct,u,v,Finset.sum_sub_distrib,d,hN]

private theorem adj_mean {r : X} : ((1 : Matrix X X ℚ)-meanMatrix X).adjugate = meanMatrix X := by
  classical
  have : Nonempty X := ⟨r⟩
  have hN : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let J := meanMatrix X
  let Q := (1 : Matrix X X ℚ)-J
  have hdet : Q.det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨(fun _ => 1),?_,?_⟩
    · intro h; simpa using congrFun h r
    · funext i
      simp [Q,J,Matrix.one_apply, Matrix.mulVec,dotProduct,meanMatrix,hN]
  have proj : J * Q.adjugate = Q.adjugate := by
    have h := Q.mul_adjugate
    change (1-J)*Q.adjugate = _ at h
    rw [sub_mul,one_mul,hdet,zero_smul] at h
    exact (sub_eq_zero.mp h).symm
  ext i j
  calc
    Q.adjugate i j = (J * Q.adjugate) i j := congrFun (congrFun proj.symm i) j
    _ = (J * Q.adjugate) j j := rfl
    _ = Q.adjugate j j := congrFun (congrFun proj j) j
    _ = _ := adj_mean_diag j


/-- A finite rational transition matrix which reaches the uniform kernel in k
steps has every rooted cofactor equal to the uniform atom size. -/
theorem mean_cofactor (A : Matrix X X ℚ) (r : X) (k : ℕ)
    (pow_eq : A^k = meanMatrix X) (fixed : A * meanMatrix X = meanMatrix X) :
    (1-A).adjugate r r = (Fintype.card X : ℚ)⁻¹ := by
  let J := meanMatrix X
  let D := A-J
  let K := 1-D
  have aj : A*J=J := fixed
  have ja : J*A=J := by
    calc
      J*A = A*J := by dsimp [J]; rw [←pow_eq, ←pow_succ, ←pow_succ']
      _ = J := aj
  have iterate (i : ℕ) : A^i * J = J := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,Matrix.mul_assoc,aj,ih]
  have jj : J*J=J := by simpa only [pow_eq] using iterate k
  have powers (i : ℕ) : D^(i+1) = A^(i+1)-J := by
    induction i with
    | zero => simp [D]
    | succ i ih =>
      rw [pow_succ D,ih,pow_succ A]
      change (A ^ (i+1)-J)*(A-J)=_
      rw [mul_sub,sub_mul,sub_mul,ja,jj,iterate,←pow_succ]
      abel
  have nil : IsNilpotent D := by
    refine ⟨k+1,?_⟩
    rw [powers,pow_succ,pow_eq]
    exact sub_eq_zero.mpr ja
  have charD : D.charpoly = Polynomial.X^(Fintype.card X) := by
    exact sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp
      (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent nil))
  have detK : K.det = 1 := by
    have h := Matrix.eval_charpoly D 1
    rw [charD] at h
    simpa [K] using h.symm
  have kj : K*J=J := by
    dsimp [K,D]
    rw [sub_mul,sub_mul,one_mul,aj,jj,sub_self,sub_zero]
  have jk : J*K=J := by
    dsimp [K,D]
    rw [mul_sub,mul_sub,mul_one,ja,jj,sub_self,sub_zero]
  have fact : 1-A = (1-J)*K := by
    rw [sub_mul,one_mul,jk]
    dsimp [K,D]
    abel
  have adjK : K.adjugate * K = 1 := by rw [Matrix.adjugate_mul,detK,one_smul]
  have fixedK : K.adjugate * J = J := by
    calc
      _ = K.adjugate*(K*J) := by rw [kj]
      _ = J := by rw [←Matrix.mul_assoc,adjK,one_mul]
  have adjA : (1-A).adjugate = J := by
    rw [fact,Matrix.adjugate_mul_distrib,adj_mean (r:=r)]
    exact fixedK
  rw [adjA]
  rfl

end OMA.A175809

namespace OMA.A175809

/-- Each word shifts left and receives an independent fair final bit. -/
def fairMatrix (k : ℕ) : Matrix (Fin (k+1) → Bool) (Fin (k+1) → Bool) ℚ :=
  fun x y => (1/2:ℚ) * ((if y = Fin.snoc (Fin.tail x) false then 1 else 0) +
                           (if y = Fin.snoc (Fin.tail x) true then 1 else 0))

end OMA.A175809

namespace OMA.A175809

open Matrix
open scoped Classical

/-- The overlap of the last k+1-j letters of x with the first k+1-j of y. -/
private def overlap {k : ℕ} (j : ℕ) (x y : Fin (k+1) → Bool) : Prop :=
  ∀ (i : Fin (k+1)) (h : i.val+j < k+1), x ⟨i.val+j,h⟩ = y i

private theorem shift_inside {k : ℕ} (x : Fin (k+1) → Bool) (b : Bool)
    {i : ℕ} (hi : i<k) :
    Fin.snoc (α := fun _ : Fin (k+1) => Bool) (Fin.tail x) b (⟨i,by omega⟩ : Fin (k+1)) = x ⟨i+1,by omega⟩ := by
  exact Fin.snoc_castSucc (α := fun _ : Fin (k+1) => Bool) b (Fin.tail x) ⟨i,hi⟩

private theorem overlap_step {k j : ℕ} (hj : j ≤ k) (x y : Fin (k+1) → Bool) (b : Bool) :
    overlap j (Fin.snoc (Fin.tail x) b) y ↔
      overlap (j+1) x y ∧ b = y ⟨k-j,by omega⟩ := by
  constructor
  · intro h
    constructor
    · intro i hi
      have h' := h i (by omega)
      rw [shift_inside x b (by omega)] at h'
      simpa only [Nat.add_assoc] using h'
    · have h' := h ⟨k-j,by omega⟩ (by simp; omega)
      have eq : (⟨(k-j)+j,by omega⟩ : Fin (k+1)) = Fin.last k := by ext; simp; omega
      simpa only [eq,Fin.snoc_last] using h'
  · rintro ⟨h,hb⟩ i hi
    by_cases mid : i.val+j<k
    · rw [shift_inside x b mid]
      exact h i (by omega)
    · have top : (⟨i.val+j,hi⟩ : Fin (k+1)) = Fin.last k := by ext; simp; omega
      have idx : i = ⟨k-j,by omega⟩ := by ext; simp; omega
      rw [top,Fin.snoc_last,idx,hb]

private theorem shift_mul {k : ℕ} (B : Matrix (Fin (k+1) → Bool) (Fin (k+1) → Bool) ℚ)
    (x y : Fin (k+1) → Bool) :
    (fairMatrix k * B) x y =
      (1/2 : ℚ) * (B (Fin.snoc (Fin.tail x) false) y + B (Fin.snoc (Fin.tail x) true) y) := by
  classical
  simp [Matrix.mul_apply, fairMatrix,add_mul,mul_add,Finset.sum_add_distrib,ite_mul]

private theorem fair_power_entry (k j : ℕ) (hj : j ≤ k+1) (x y : Fin (k+1) → Bool) :
    ((fairMatrix k)^j) x y = if overlap j x y then (1/2 : ℚ)^j else 0 := by
  classical
  induction j generalizing x with
  | zero =>
    have eq : overlap 0 x y ↔ x=y := by
      constructor
      · intro h
        funext i
        exact h i (by simpa using i.isLt)
      · rintro rfl i hi
        rfl
    simp [eq,Matrix.one_apply]
  | succ j ih =>
    have h : j ≤ k := by omega
    rw [pow_succ',shift_mul,ih (by omega),ih (by omega),overlap_step h,overlap_step h]
    by_cases equal : overlap (j+1) x y
    · cases y (⟨k-j,by omega⟩ : Fin (k+1)) <;> simp [equal,pow_succ] <;> ring
    · simp [equal]

theorem fair_pow_mean (k : ℕ) : (fairMatrix k)^(k+1) = meanMatrix (Fin (k+1) → Bool) := by
  ext x y
  rw [fair_power_entry k (k+1) le_rfl]
  have all : overlap (k+1) x y := by intro i hi; omega
  simp [all,meanMatrix,one_div]

theorem fair_fix_mean (k : ℕ) :
    fairMatrix k * meanMatrix (Fin (k+1) → Bool) = meanMatrix (Fin (k+1) → Bool) := by
  ext x y
  rw [shift_mul]
  unfold meanMatrix
  ring

theorem fair_root_cofactor (k : ℕ) (r : Fin (k+1) → Bool) :
    ((1 - fairMatrix k).updateRow r (Pi.single r 1)).det = ((2:ℚ)^(k+1))⁻¹ := by
  rw [←Matrix.adjugate_apply, mean_cofactor (fairMatrix k) r (k+1) (fair_pow_mean k) (fair_fix_mean k)]
  simp

end OMA.A175809

namespace OMA.A175809

/-- The switch indexed by a word of length k assigns the two outgoing
letters to the two words with that suffix. -/
def switchPerm (k : ℕ) (S : Finset (Fin k → Bool)) : Equiv.Perm (Fin (k+1) → Bool) where
  toFun x := Fin.snoc (Fin.tail x) (x 0 ^^ decide (Fin.tail x ∈ S))
  invFun y := Fin.cons (y (Fin.last k) ^^ decide (Fin.init y ∈ S)) (Fin.init y)
  left_inv x := by simp
  right_inv y := by simp

theorem switch_shift (k : ℕ) (S : Finset (Fin k → Bool)) (x : Fin (k+1) → Bool) (i : Fin k) :
    switchPerm k S x i.castSucc = x i.succ := by simp [switchPerm,Fin.tail]

theorem switch_injective (k : ℕ) : Function.Injective (switchPerm k) := by
  intro S T eq
  ext t
  have ht := congrArg (fun f : Equiv.Perm (Fin (k+1) → Bool) =>
    f (Fin.cons false t) (Fin.last k)) eq
  simpa [switchPerm] using ht

theorem switch_exists_unique {k : ℕ} (f : Equiv.Perm (Fin (k+1) → Bool))
    (hf : ∀ x (i : Fin k), f x i.castSucc = x i.succ) :
    ∃! S : Finset (Fin k → Bool), switchPerm k S = f := by
  let lastBit (x : Fin (k+1) → Bool) := f x (Fin.last k)
  let S := Finset.univ.filter (fun t : Fin k → Bool => lastBit (Fin.cons false t) = true)
  have image (x : Fin (k+1) → Bool) : f x = Fin.snoc (Fin.tail x) (lastBit x) := by
    have e : Fin.init (f x) = Fin.tail x := funext (hf x)
    conv_rhs => rw [←e]
    exact (Fin.snoc_init_self (f x)).symm
  have bit (t : Fin k → Bool) (b : Bool) :
      (b ^^ decide (t ∈ S)) = lastBit (Fin.cons b t) := by
    have opposite : lastBit (Fin.cons false t) ≠ lastBit (Fin.cons true t) := by
      intro eq
      have collide : f (Fin.cons false t) = f (Fin.cons true t) := by
        rw [image (Fin.cons false t), image (Fin.cons true t),Fin.tail_cons, Fin.tail_cons,eq]
      have bad := congrFun (f.injective collide) 0
      simp at bad
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and, Bool.decide_eq_true]
    cases b <;> cases h₀ : lastBit (Fin.cons false t) <;>
      cases h₁ : lastBit (Fin.cons true t) <;> simp_all
  have hs : switchPerm k S = f := by
    apply Equiv.ext
    intro x
    rw [image]
    change Fin.snoc (α:=fun _ : Fin (k+1) => Bool) (Fin.tail x) _ = _
    congr 1
    simpa only [Fin.cons_self_tail] using bit (Fin.tail x) (x 0)
  exact ⟨S, hs, fun T hT => switch_injective k (hT.trans hs.symm)⟩

end OMA.A175809

namespace OMA.A175809
open Matrix
open scoped Classical
private abbrev Bits (k : ℕ) := Fin k → Bool

private def leftSign {k : ℕ} (r : Bits (k+1)) (t : Bits k) (x : Bits (k+1)) : ℚ :=
  if t = Fin.tail x then (if x=r then 0 else if x 0 then -1 else 1) else 0

private def rightDiff {k : ℕ} (t : Bits k) (y : Bits (k+1)) : ℚ :=
  (if y = Fin.snoc t false then 1 else 0) - (if y = Fin.snoc t true then 1 else 0)

private theorem delta_sum {k : ℕ} (S : Finset (Bits k)) (r x y : Bits (k+1)) :
    (∑ t ∈ S, vecMulVec (leftSign r t) (rightDiff t)) x y =
    if Fin.tail x ∈ S then (if x=r then 0 else if x 0 then -1 else 1) *
      rightDiff (Fin.tail x) y else 0 := by
  rw [Matrix.sum_apply,Finset.sum_eq_ite (Fin.tail x) (by
    intro t _ h
    simp [vecMulVec_apply,leftSign,h])]
  simp [vecMulVec_apply,leftSign]

private theorem rooted_switch_sum {k : ℕ} (S : Finset (Bits k)) (r : Bits (k+1)) :
    rootedMatrix (switchPerm k S) r =
      rootedMatrix (switchPerm k ∅) r + ∑ t ∈ S, vecMulVec (leftSign r t) (rightDiff t) := by
  ext x y
  rw [Matrix.add_apply,delta_sum]
  by_cases hr : x = r
  · simp [hr,rootedMatrix]
  have flip (b : Bool) : (Fin.snoc (Fin.tail x) b : Bits (k+1)) = y ↔ y = Fin.snoc (Fin.tail x) b := eq_comm
  by_cases hs : Fin.tail x ∈ S <;> cases hb : x 0 <;>
    simp [rootedMatrix,switchPerm,hr,hs,hb,rightDiff,flip]

private theorem rooted_switch_mean {k : ℕ} (r : Bits (k+1)) :
    rootedMatrix (switchPerm k ∅) r +
      (1/2:ℚ) • ∑ t, vecMulVec (leftSign r t) (rightDiff t) =
      ((1-fairMatrix k).updateRow r (Pi.single r 1)) := by
  ext x y
  rw [Matrix.add_apply,Matrix.smul_apply,delta_sum]
  by_cases hr : x = r
  · subst x
    simp [rootedMatrix,Pi.single_apply,eq_comm]
  have flip (b : Bool) : (Fin.snoc (Fin.tail x) b : Bits (k+1)) = y ↔ y = Fin.snoc (Fin.tail x) b := eq_comm
  cases hb : x 0 <;>
    simp [hr,hb,rootedMatrix,switchPerm,rightDiff,Matrix.one_apply,fairMatrix,flip] <;> ring

/-- The proportion of single-cycle switch tables is the rooted cofactor
of the matrix that chooses each next bit with probability one half. -/
theorem cyclic_switch_average (k : ℕ) (r : Bits (k+1)) :
    (((Finset.univ : Finset (Finset (Fin k → Bool))).filter
       (fun S => (switchPerm k S).IsCycleOn Set.univ)).card : ℚ) =
      (2:ℚ)^(2^k) * (1 - fairMatrix k).adjugate r r := by
  classical
  have av := det_switch_sum (Finset.univ : Finset (Bits k)) (rootedMatrix (switchPerm k ∅) r)
    (leftSign r) rightDiff
  rw [rooted_switch_mean, ←Matrix.adjugate_apply] at av
  simp only [Finset.powerset_univ,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin] at av
  rw [←av,Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro S _
  rw [←rooted_switch_sum, ←rootedDet, rootedDet_eq]


/-- Number of switch tables that yield a single cycle. -/
theorem count_switch_cycles (k : ℕ) :
    ((Finset.univ : Finset (Finset (Fin k → Bool))).filter
      (fun S => (switchPerm k S).IsCycleOn Set.univ)).card = 2^(2^k-(k+1)) := by
  have bound : k+1 ≤ 2^k := Nat.lt_two_pow_self
  have h := cyclic_switch_average k (fun _ => false)
  rw [Matrix.adjugate_apply, fair_root_cofactor,
    ←pow_sub₀ (2:ℚ) (by norm_num : (2:ℚ) ≠ 0) bound] at h
  exact_mod_cast h

/-- The same enumeration, expressed directly as a count of permutations. -/
theorem count_shift_cycles (k : ℕ) :
    ((Finset.univ : Finset (Equiv.Perm (Fin (k+1) → Bool))).filter
      (fun f => (∀ x (i : Fin k), f x i.castSucc = x i.succ) ∧ f.IsCycleOn Set.univ)).card =
        2^(2^k-(k+1)) := by
  rw [←count_switch_cycles]
  symm
  apply Finset.card_bij (fun S _ => switchPerm k S)
  · intro S hS
    simpa using ⟨switch_shift k S, (Finset.mem_filter.mp hS).2⟩
  · intro _ _ _ _ eq
    exact switch_injective _ eq
  · intro f hf
    obtain ⟨hshift,hcyc⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨S,eq,_⟩ := switch_exists_unique f hshift
    exact ⟨S, by simpa [eq] using hcyc, eq⟩

end OMA.A175809

namespace OMA.A175809
open OMA.S_oeis_a175809

theorem exact_minLen (n : ℕ) (hn : 1 ≤ n) : minLen (2^n) = 2^n := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨f,hs,hc⟩ := shift_cycle k
    exact minLen_power_eq_of_cycle f hs hc

theorem exact_count (k : ℕ) : a (2^(k+1)) = 2^(2^k-(k+1)) := by
  classical
  let G := (Finset.univ : Finset (Equiv.Perm (Fin (k+1) → Bool))).filter
    (fun f => (∀ x (i : Fin k), f x i.castSucc = x i.succ) ∧ f.IsCycleOn Set.univ)
  have eq : {s : List Bool | s.length=2^(k+1) ∧ IsSuper (2^(k+1)) s}
      = (cutWord (k:=k)) '' (↑G : Set _) := by
    ext s
    constructor
    · rintro ⟨hl,hs⟩
      obtain ⟨f,shift,cyc,hit⟩ := cutWord_exists hs hl
      exact ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,shift,cyc⟩,hit⟩
    · rintro ⟨f,hf,rfl⟩
      obtain ⟨shift,cyc⟩ := (Finset.mem_filter.mp hf).2
      exact ⟨cutWord_length _,cutWord_super _ shift cyc⟩
  have inj : Set.InjOn (cutWord (k:=k)) (↑G : Set _) := by
    intro f hf g hg same
    obtain ⟨s,c⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨t,d⟩ := (Finset.mem_filter.mp hg).2
    exact cutWord_injective s c t d same
  unfold a
  rw [exact_minLen _ (by omega),eq,inj.ncard_image,Set.ncard_coe_finset]
  exact count_shift_cycles k

end OMA.A175809

namespace OMA.A175809
open Finset OMA.S_oeis_a175809

private theorem zero_split (s : List Bool) :
    (∃ t, s = List.replicate t false) ∨
      ∃ u t, s = u ++ true :: List.replicate t false := by
  induction s with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b s ih =>
    rcases ih with ⟨t,rfl⟩ | ⟨u,t,rfl⟩
    · cases b with
      | false => exact Or.inl ⟨t+1,by simp [List.replicate_succ]⟩
      | true => exact Or.inr ⟨[],t,rfl⟩
    · exact Or.inr ⟨b::u,t,rfl⟩

private theorem zero_split_super {b : ℕ} (hb : 1 ≤ b) {s : List Bool} (h : IsSuper b s) :
    ∃ u t, s = u ++ true :: List.replicate t false := by
  rcases zero_split s with ⟨t,rfl⟩ | H
  · have one := h 1 le_rfl hb
    have mem := one.subset (show true ∈ bin 1 by decide)
    simp at mem
  · exact H

private theorem pred_append {k : ℕ} {s : List Bool} (hs : IsSuper (2^(k+1)-1) s)
    (hl : s.length=2^(k+1)-1) : IsSuper (2^(k+1)) (s++[false]) := by
  have big : k+1 < 2^(k+1) := Nat.lt_two_pow_self
  obtain ⟨u,t,eq⟩ := zero_split_super (by omega) hs
  obtain ⟨f,_,info,cover⟩ := saturated_starts (k:=k) (C:=tails k) id
    (fun _ h => mem_tails.mp h) (fun w hw => by simp [←mem_tails.mp hw])
    (all_windows hs) (by have h := weight_tails k; simp only [id_eq,hl]; omega)
  have bit : s[u.length]?=some true := by rw [eq]; simp
  obtain ⟨w,hw,iw⟩ := cover _ bit
  have room := (info w hw).2.2.1
  rw [iw,eq] at room
  simp only [List.length_append,List.length_cons,List.length_replicate] at room
  intro v lo hi
  by_cases e : v=2^(k+1)
  · rw [e,bin_two_pow,eq,List.append_assoc,List.cons_append,←List.replicate_succ']
    refine ⟨u,List.replicate (t-k) false,?_⟩
    simp only [List.append_assoc,List.cons_append,List.replicate_append_replicate]
    rw [show k+1+(t-k) = t+1 by omega]
  · exact (hs v lo (by omega)).trans (List.prefix_append ..).isInfix

private theorem zero_trim {s p : List Bool} {t : ℕ} (eq : s=p++List.replicate t false)
    {w : List Bool} (short : w.length<t) (found : (true::w) <:+: s) :
    (true::w) <:+: s.dropLast := by
  obtain ⟨l,r,er⟩ := found
  have after : r ≠ [] := by
    rintro rfl
    simp only [List.append_nil] at er
    have size := congrArg List.length (er.trans eq)
    simp only [List.length_append,List.length_cons,List.length_replicate] at size
    have hbit : (p++List.replicate t false)[l.length]?=some true := by
      rw [←eq,←er]
      simp
    rw [List.getElem?_append_right (by omega : p.length ≤ l.length),List.getElem?_replicate] at hbit
    split at hbit <;> contradiction
  rw [←er,List.append_assoc, ←List.append_assoc,List.dropLast_append_of_ne_nil after]
  exact ⟨l,r.dropLast,rfl⟩

private theorem power_trim {k : ℕ} {s : List Bool} (hs : IsSuper (2^(k+1)) s)
    (hl : s.length=2^(k+1)) :
    IsSuper (2^(k+1)-1) s.dropLast ∧ s.dropLast++[false]=s := by
  have big : k+1 < 2^(k+1) := Nat.lt_two_pow_self
  obtain ⟨u,t,eq⟩ := zero_split_super (by omega) hs
  obtain ⟨f,_,info,cover,long⟩ := power_starts k hs hl
  have bit : s[u.length]?=some true := by rw [eq]; simp
  obtain ⟨w,hw,iw⟩ := cover _ bit
  have detail := info w hw
  have room := detail.2.2
  rw [iw,eq] at room
  simp only [List.length_append,List.length_cons,List.length_replicate] at room
  have decode := detail.2.1
  rw [iw,eq,List.drop_left] at decode
  simp only [List.take_succ_cons,List.take_replicate,Nat.min_eq_left (by omega : k≤t),
    List.cons.injEq,true_and] at decode
  rw [decode,iw,eq,List.drop_left] at long
  have lx := long.length_le
  simp only [List.length_cons,List.length_replicate] at lx
  have eq' : s=(u++[true])++List.replicate t false := by simpa using eq
  constructor
  · intro v lo hi
    obtain ⟨w,hw,rfl⟩ := short_repr (k+1) v lo (by omega)
    have found := hs (wordValue w) lo (by omega)
    rw [(word_spec w).2.2] at found ⊢
    exact zero_trim eq' (by omega) found
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
    rw [eq',List.replicate_succ',←List.append_assoc,List.dropLast_concat]

/-- Appending the last zero puts an extremal word for 1 through 2^n−1
in bijection with an extremal word for 1 through 2^n. -/
theorem last_zero_counts (n : ℕ) (hn : 2≤n) (hp : minLen (2^n)=2^n) :
    minLen (2^n-1)=2^n-1 ∧ a (2^n-1)=a (2^n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  let N := 2^(k+1)
  have big : k+1 < N := Nat.lt_two_pow_self
  obtain ⟨s,hl,hs⟩ := exists_shortest N
  have size : s.length=N := hl.trans hp
  have trim := power_trim hs size
  have pred : minLen (N-1)=N-1 := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨s.dropLast,by simp [size],trim.1⟩
    · obtain ⟨p,pl,ps⟩ := exists_shortest (N-1)
      rw [←pl]
      exact super_pred_length (k+1) (by omega) ps
  refine ⟨pred,?_⟩
  change Set.ncard {w : List Bool | w.length=minLen (N-1) ∧ IsSuper (N-1) w} =
    Set.ncard {w : List Bool | w.length=minLen N ∧ IsSuper N w}
  rw [pred,hp]
  apply Set.ncard_congr (fun w _ => w++[false])
  · rintro w ⟨l,sw⟩
    exact ⟨by simp [l]; omega,pred_append sw l⟩
  · intro a b _ _ e
    exact List.append_cancel_right e
  · rintro w ⟨l,sw⟩
    have ht := power_trim sw l
    exact ⟨w.dropLast,⟨by simp [l,N],ht.1⟩,ht.2⟩

end OMA.A175809

namespace OMA.A175809
open Finset OMA.S_oeis_a175809

private theorem rigid_windows {k : ℕ} (hk : 0<k) {s : List Bool} {C : Finset (List Bool)}
    (lens : ∀ w∈C, w.length=k) (occ : ∀ w∈C, (true::w) <:+: s)
    (total : (∑ w∈C, (1+zeros w)) = s.length) :
    (∃ f : List Bool → ℕ, ∀ u w v : List Bool, w.length=k →
      s=u++((true::w)++v) → f w=u.length) ∧ (∀ u : List Bool, s≠u++[true]) := by
  classical
  obtain ⟨f,_,info,cover⟩ := saturated_starts (k:=k) id lens
    (by intro w hw; simp [←lens w hw]) occ total
  constructor
  · refine ⟨f,?_⟩
    intro u w v len eq
    obtain ⟨z,hz,h⟩ := cover u.length (by simp [eq])
    have d := (info z hz).2.1
    rw [h,eq,List.drop_left] at d
    have zw : w=z := (List.cons.inj (by simpa [←len] using d : true::w=true::z)).2
    simpa [zw] using h
  · intro u eq
    obtain ⟨z,hz,h⟩ := cover u.length (by simp [eq])
    have l := (info z hz).2.2.1
    rw [h,eq] at l
    simp only [List.length_append,List.length_singleton] at l
    omega

private def markedRun (n : ℕ) (p : List Bool × List Bool) : List Bool :=
  p.1 ++ (List.replicate n true ++ false::p.2)

private theorem grow_super {k : ℕ} {u v : List Bool}
    (source : IsSuper (2^(k+1)-2) (u++(List.replicate k true++v))) :
    IsSuper (2^(k+1)-1) (u++(List.replicate (k+1) true++v)) := by
  intro i lo hi
  by_cases eq : i=2^(k+1)-1
  · rw [eq,bin_max]
    exact ⟨u,v,List.append_assoc ..⟩
  · have big : 0<2^(k+1) := by positivity
    have len : (bin i).length ≤ k+1 := by
      simpa only [bin,List.length_map,List.length_reverse] using
        (Nat.digits_length_le_iff (k:=k+1) (by decide : 1<2) i).mpr (by omega)
    have ne : bin i ≠ List.replicate (k+1) true := by rw [←bin_max]; exact bin_injective.ne eq
    exact (run_surgery u v (k+1) len ne).mpr (source _ lo (by omega))

private theorem pair_ext {p q : List Bool × List Bool} {n : ℕ}
    (eq : markedRun n p=markedRun n q) (len : p.1.length=q.1.length) : p=q := by
  obtain ⟨h,t⟩ := List.append_inj eq len
  exact Prod.ext h (by simpa using t)

private theorem upper_cut (k : ℕ) {s : List Bool} (hl : s.length = 2^(k+2)-1)
    (hs : IsSuper (2^(k+2)-1) s) :
    ∃! p : List Bool × List Bool, markedRun (k+2) p=s := by
  have weight := weight_tails (k+1)
  change (∑ w∈tails (k+1), (1+zeros w))+1=2^(k+2) at weight
  obtain ⟨⟨f,rigid⟩,ending⟩ := rigid_windows (k:=k+1) (by omega)
    (C:=tails (k+1)) (fun _ hw => mem_tails.mp hw) (all_windows hs) (by omega)
  have big : 2 ≤ 2^(k+2) := by have := @Nat.lt_two_pow_self (k+2); omega
  have block := hs (2^(k+2)-1) (by omega) le_rfl
  rw [bin_max] at block
  have cut : (List.replicate (k+2) true++[false]) <:+: s := by
    by_contra bad
    obtain ⟨u,eq⟩ := run_at_end (by omega : 2≤k+2) block bad
    exact ending (u++[true]) (by simp [eq,List.append_assoc])
  obtain ⟨u,v,e⟩ := cut
  have witness : markedRun (k+2) (u,v)=s := by simpa [markedRun,List.append_assoc] using e
  have pos (p) (h : markedRun (k+2) p=s) :
      f (List.replicate (k+1) true)=p.1.length := by
    apply rigid p.1 _ (false::p.2) (by simp)
    simpa only [markedRun,List.replicate_succ (n:=k+1)] using h.symm
  exact ⟨(u,v),witness,fun q h => pair_ext (h.trans witness.symm) ((pos q h).symm.trans (pos _ witness))⟩

private theorem lower_cut (k : ℕ) {s : List Bool} (hl : s.length = 2^(k+2)-2)
    (hs : IsSuper (2^(k+2)-2) s) :
    ∃! p : List Bool × List Bool, markedRun (k+1) p=s := by
  let z := List.replicate (k+1) true
  let C := (tails (k+1)).erase z
  have zm : z∈tails (k+1) := mem_tails.mpr (by simp [z])
  have weight := weight_tails (k+1)
  rw [← add_sum_erase (tails (k+1)) _ zm] at weight
  have z0 : zeros z=0 := by simp [z,List.replicate_succ,zeros]
  have sum : (∑ w∈C, (1+zeros w))=s.length := by
    change 1+zeros z+(∑ w∈C, (1+zeros w))+1=2^(k+2) at weight
    omega
  obtain ⟨⟨f,rigid⟩,_⟩ := rigid_windows (k:=k+1) (by omega) (C:=C)
    (fun _ hw => mem_tails.mp (mem_erase.mp hw).2) (windows_pred_two _ hs) sum
  let w := List.replicate k true ++ [false]
  have len : w.length=k+1 := by simp [w]
  have neq : w≠z := by
    intro eq
    have a : false∈w := by simp [w]
    rw [eq] at a
    simp [z] at a
  obtain ⟨u,v,e⟩ := windows_pred_two (k+1) hs w (mem_erase.mpr ⟨neq,mem_tails.mpr len⟩)
  have witness : markedRun (k+1) (u,v)=s := by simpa [markedRun,w,List.replicate_succ,List.append_assoc] using e
  have pos (p) (h : markedRun (k+1) p=s) : f w=p.1.length := by
    apply rigid p.1 w p.2 len
    simpa [markedRun,w,List.replicate_succ,List.append_assoc] using h.symm
  exact ⟨(u,v),witness,fun q h => pair_ext (h.trans witness.symm) ((pos q h).symm.trans (pos _ witness))⟩

private theorem count_marked {C : Set (List Bool × List Bool)} {A : Set (List Bool)}
    (f : List Bool × List Bool → List Bool) (mem : ∀ p, p∈C ↔ f p∈A)
    (unique : ∀ s∈A, ∃! p, f p=s) : C.ncard=A.ncard := by
  apply Set.ncard_congr (fun p _ => f p)
  · exact fun p hp => (mem p).mp hp
  · intro p q hp hq eq
    exact (unique (f q) ((mem q).mp hq)).unique eq rfl
  · intro s hs
    obtain ⟨p,eq,_⟩ := unique s hs
    exact ⟨p,(mem p).mpr (eq ▸ hs),eq⟩

theorem middle_counts (n : ℕ) (hn : 2≤n) (hpred : minLen (2^n-1)=2^n-1) :
    minLen (2^n-2)=2^n-2 ∧ a (2^n-2)=a (2^n-1) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
  have upper := pred_two_upper (k+1) hpred.le
  obtain ⟨s,ls,hs⟩ := exists_shortest (2^(k+2)-2)
  have lower := super_pred_two_length (k+2) hn hs
  rw [ls] at lower
  have lm := le_antisymm upper lower
  refine ⟨lm,?_⟩
  let low : Set (List Bool) := {s | s.length=2^(k+2)-2 ∧ IsSuper (2^(k+2)-2) s}
  let high : Set (List Bool) := {s | s.length=2^(k+2)-1 ∧ IsSuper (2^(k+2)-1) s}
  let cuts : Set (List Bool × List Bool) := {p | markedRun (k+1) p∈low}
  unfold a
  rw [lm,hpred]
  change low.ncard=high.ncard
  have lc : cuts.ncard=low.ncard := count_marked (markedRun (k+1)) (fun _ => Iff.rfl)
    (fun _ h => lower_cut k h.1 h.2)
  rw [←lc]
  apply count_marked (markedRun (k+2)) _ (fun _ h => upper_cut k h.1 h.2)
  intro p
  have big : 2≤2^(k+2) := by have := @Nat.lt_two_pow_self (k+2); omega
  change ((markedRun (k+1) p).length=_ ∧ _) ↔ ((markedRun (k+2) p).length=_ ∧ _)
  have len : (markedRun (k+1) p).length+1=(markedRun (k+2) p).length := by
    simp [markedRun]; omega
  constructor
  · rintro ⟨l,h⟩
    exact ⟨by omega,grow_super (u:=p.1) (v:=false::p.2) h⟩
  · rintro ⟨l,h⟩
    exact ⟨by omega,edit_super (u:=p.1) (v:=false::p.2) h⟩

end OMA.A175809

theorem OMA.solution : type_of% @OMA.S_oeis_a175809.main := by
  constructor
  · intro n hn
    obtain ⟨pred,_⟩ := OMA.A175809.last_zero_counts n (by omega)
      (OMA.A175809.exact_minLen n (by omega))
    have middle := OMA.A175809.middle_counts n (by omega) pred
    exact OMA.A175809.equal_pred_three n hn middle.1.le
  constructor
  · intro n hn
    obtain ⟨pred,last⟩ := OMA.A175809.last_zero_counts n hn
      (OMA.A175809.exact_minLen n (by omega))
    exact ⟨(OMA.A175809.middle_counts n hn pred).2,last⟩
  · intro n hn _
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simpa using OMA.A175809.exact_count k
