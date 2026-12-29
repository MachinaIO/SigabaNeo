import PE.ExpLUT.MergeScan

/-!
# Stable selection and expansion on a flat bank

Indices are zero based. A destination reads the source with the same
rank in its stream. Unselected destinations and missing sources use z.
-/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.StreamRoute

variable {A : Type*} {n i j d R k w : ℕ} {f g : ℕ → Bool} {p : ℕ → ℕ} {b : Bool}

def picked (n : ℕ) (f : ℕ → Bool) (x : ℕ → A) : List A :=
  ((List.range n).filter f).map x

def rank (f : ℕ → Bool) (i : ℕ) := ((List.range i).filter f).length

def route (z : A) (n : ℕ) (f g : ℕ → Bool) (x : ℕ → A) (i : ℕ) : A :=
  if g i then (picked n f x)[rank g i]?.getD z else z

@[simp] theorem picked_length (n : ℕ) (f : ℕ → Bool) (x : ℕ → A) :
    (picked n f x).length = rank f n := by simp [picked, rank]

theorem picked_at_rank (x : ℕ → A) (hi : i < n) (hf : f i = true) :
    (picked n f x)[rank f i]? = some (x i) := by
  rw [show n = i + 1 + (n - (i + 1)) by omega, picked, List.range_add,
    List.range_succ, List.filter_append, List.filter_append, List.map_append,
    List.map_append, List.append_assoc, List.getElem?_append_right (by simp [rank])]
  simp [rank, hf]

@[simp] theorem route_off (z : A) (n : ℕ) (f : ℕ → Bool) (x : ℕ → A) (hg : g i = false) :
    route z n f g x i = z := by simp [route, hg]

theorem route_rank (z : A) (x : ℕ → A) (hg : g i = true) (hj : j < n)
    (hf : f j = true) (h : rank g i = rank f j) :
    route z n f g x i = x j := by
  simp [route, hg, h, picked_at_rank x hj hf]

/-- A matching from destinations to sources, restricted to the two selected
subsets of the bank. Strict order on destinations implies injectivity. -/
structure Matching (n : ℕ) (f g : ℕ → Bool) (p : ℕ → ℕ) : Prop where
  maps : ∀ i < n, g i = true → p i < n ∧ f (p i) = true
  onto : ∀ j < n, f j = true → ∃ i < n, g i = true ∧ p i = j
  mono : ∀ i < n, g i = true → ∀ j < n, g j = true → i < j → p i < p j

private theorem increasing_unique {l r : List ℕ}
    (hl : l.Pairwise (· < ·)) (hr : r.Pairwise (· < ·)) (hm : ∀ i, i ∈ l ↔ i ∈ r) :
    l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => have := hm b; simp at this
  | cons a l ih =>
    cases r with
    | nil => have := hm a; simp at this
    | cons b r =>
      obtain ⟨ha, hlt⟩ := List.pairwise_cons.mp hl
      obtain ⟨hb, hrt⟩ := List.pairwise_cons.mp hr
      have he : a = b := by
        by_contra hn
        have har : a ∈ r := by simpa [hn] using (hm a).mp (by simp)
        have hbl : b ∈ l := by simpa [Ne.symm hn] using (hm b).mpr (by simp)
        exact (Nat.lt_asymm (ha b hbl) (hb a har))
      subst b
      congr 1
      apply ih hlt hrt
      intro i
      by_cases h : i = a
      · subst i
        exact iff_of_false (fun hi => (Nat.lt_irrefl a) (ha a hi))
          (fun hi => (Nat.lt_irrefl a) (hb a hi))
      · simpa [h] using hm i

theorem Matching.indices (h : Matching n f g p) :
    picked n g p = (List.range n).filter f := by
  have hs : ∀ a : ℕ → Bool, ((List.range n).filter a).Pairwise (· < ·) :=
    fun a => List.Pairwise.filter a List.pairwise_lt_range
  have hp : (picked n g p).Pairwise (· < ·) := by
    rw [picked, List.pairwise_map]
    apply (hs g).imp_of_mem
    simp only [List.mem_filter, List.mem_range]
    exact fun {i j} hi hj => h.mono i hi.1 hi.2 j hj.1 hj.2
  have hm : ∀ j, j ∈ picked n g p ↔ j ∈ (List.range n).filter f := by
    simp only [picked, List.mem_map, List.mem_filter, List.mem_range]
    intro j
    constructor
    · rintro ⟨i, ⟨hi, hg⟩, rfl⟩
      exact h.maps i hi hg
    · rintro ⟨hj, hf⟩
      obtain ⟨i, hi, hg, rfl⟩ := h.onto j hj hf
      exact ⟨i, ⟨hi, hg⟩, rfl⟩
  exact increasing_unique hp (hs f) hm

theorem Matching.count_eq (h : Matching n f g p) : rank g n = rank f n := by
  simpa only [picked_length, rank] using congrArg List.length h.indices

theorem Matching.picked_eq (h : Matching n f g p) (x : ℕ → A) :
    picked n f x = picked n g (x ∘ p) := by
  rw [picked, ← h.indices, picked, List.map_map]
  rfl

theorem Matching.route_eq (h : Matching n f g p) (z : A) (x : ℕ → A)
    (hi : i < n) (hg : g i = true) : route z n f g x i = x (p i) := by
  simp only [route, hg, ite_true, h.picked_eq x, picked_at_rank _ hi hg, Option.getD_some]
  rfl

/-! ## Flattening the two streams of a stable partition -/

def other (f : ℕ → Bool) (i : ℕ) := !(f i)

/-- Flatten the selected stream followed by the rejected stream. -/
def packed (n : ℕ) (f : ℕ → Bool) (x : ℕ → A) :=
  picked n f x ++ picked n (other f) x

theorem packed_partition (n : ℕ) (f : ℕ → Bool) (x : ℕ → A) :
    packed n f x =
      let t := (List.range n).partition f
      (t.1 ++ t.2).map x := by
  rw [List.partition_eq_filter_filter]
  exact (List.map_append ..).symm

theorem packed_perm (n : ℕ) (f : ℕ → Bool) (x : ℕ → A) :
    (packed n f x).Perm ((List.range n).map x) := by
  rw [packed, picked, picked, ← List.map_append]
  apply List.Perm.map
  generalize List.range n = l
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases h : f a with
    | true => simpa [other, h] using ih.cons a
    | false =>
      simp [other, h]
      exact List.perm_middle.trans (ih.cons a)

@[simp] theorem packed_length (n : ℕ) (f : ℕ → Bool) (x : ℕ → A) :
    (packed n f x).length = n := by simpa using (packed_perm n f x).length_eq

theorem rank_add_other (n : ℕ) (f : ℕ → Bool) : rank f n + rank (other f) n = n := by
  simpa [packed] using packed_length n f id

theorem rank_lt (hi : i < n) (hf : f i = true) : rank f i < rank f n := by
  obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp (picked_at_rank id hi hf)
  simpa using h

/-- The new address of an old cell. Each rejected cell follows all selected cells. -/
def position (n : ℕ) (f : ℕ → Bool) (i : ℕ) :=
  if f i then rank f i else rank f n + rank (other f) i

theorem packed_at_position (x : ℕ → A) (f : ℕ → Bool) (hi : i < n) :
    (packed n f x)[position n f i]? = some (x i) := by
  unfold packed position
  cases h : f i with
  | true =>
    rw [ite_eq_left rfl, List.getElem?_append_left (by simpa using rank_lt hi h)]
    exact picked_at_rank x hi h
  | false =>
    rw [ite_eq_right (by decide : false ≠ true), List.getElem?_append_right (by simp),
      picked_length, Nat.add_sub_cancel_left]
    exact picked_at_rank x hi (by simp [other, h])

theorem position_lt (f : ℕ → Bool) (hi : i < n) : position n f i < n := by
  obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp (packed_at_position id f hi)
  simpa using h

private theorem lookup_unique {l : List ℕ} (hl : l.Nodup)
    (hi : l[i]? = some d) (hj : l[j]? = some d) : i = j := by
  obtain ⟨h, hi⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨k, hj⟩ := List.getElem?_eq_some_iff.mp hj
  exact hl.getElem_inj_iff.mp (hi.trans hj.symm)

theorem Matching.rank_eq (h : Matching n f g p) (hi : i < n) (hg : g i = true) :
    rank g i = rank f (p i) := by
  obtain ⟨hp, hf⟩ := h.maps i hi hg
  apply lookup_unique (l := picked n f id) (d := p i) _ _ (picked_at_rank id hp hf)
  · simp only [picked, List.map_id]
    exact List.nodup_range.filter _
  · rw [h.picked_eq]
    exact picked_at_rank _ hi hg

/-- The inverse table consists of the original indices in partition order. -/
def original (n : ℕ) (f : ℕ → Bool) (j : Fin n) : Fin n :=
  let t := packed n f id
  have hj : j.val < t.length := by simp [t]
  ⟨t[j.val], by
    apply List.mem_range.mp
    have hp : t.Perm (List.range n) := by simpa [t] using packed_perm n f id
    exact hp.mem_iff.mp (List.getElem_mem hj)⟩

theorem packed_original (f : ℕ → Bool) (j : Fin n) :
    (packed n f id)[j.val]? = some (original n f j).val :=
  List.getElem?_eq_getElem (by simp)

/-- Computable index permutation, also defined on empty banks. -/
def partitionPerm (n : ℕ) (f : ℕ → Bool) : Equiv.Perm (Fin n) where
  toFun i := ⟨position n f i.val, position_lt f i.isLt⟩
  invFun := original n f
  left_inv i := by
    apply Fin.ext
    exact Option.some.inj ((packed_original f ⟨_, position_lt f i.isLt⟩).symm.trans
      (packed_at_position id f i.isLt))
  right_inv j := by
    apply Fin.ext
    have hp : (packed n f id).Perm (List.range n) := by simpa using packed_perm n f id
    exact lookup_unique (hp.nodup_iff.mpr List.nodup_range)
      (packed_at_position id f (original n f j).isLt) (packed_original f j)

theorem packed_at (x : ℕ → A) (f : ℕ → Bool) (j : Fin n) :
    (packed n f x)[j.val]? = some (x ((partitionPerm n f).symm j).val) := by
  let e := partitionPerm n f
  have h := packed_at_position x f (e.symm j).isLt
  change (packed n f x)[(e (e.symm j)).val]? = _ at h
  rw [e.apply_symm_apply] at h
  exact h

/-- Read one stable partition through the positions of another. -/
def weave (z : A) (n : ℕ) (f g : ℕ → Bool) (x : ℕ → A) (i : ℕ) :=
  if g i then route z n f g x i else route z n (other f) (other g) x i

theorem weave_packed (z : A) (x : ℕ → A) (hc : rank g n = rank f n) (hi : i < n) :
    weave z n f g x i = (packed n f x)[position n g i]?.getD z := by
  cases h : g i with
  | true =>
    have hlt : rank g i < (picked n f x).length := by
      rw [picked_length, ← hc]
      exact rank_lt hi h
    simp [weave, h, position, packed, List.getElem?_append_left hlt, route]
  | false =>
    have hle : (picked n f x).length ≤ rank f n + rank (other g) i := by
      simp
    have ho : other g i = true := by simp [other, h]
    simp only [weave, route, position, h, ho, Bool.false_eq_true, ite_false, ite_true, packed,
      List.getElem?_append_right hle, picked_length, hc, Nat.add_sub_cancel_left]

theorem weave_perm (z : A) (x : ℕ → A) (hc : rank g n = rank f n) (i : Fin n) :
    weave z n f g x i.val =
      x ((partitionPerm n f).symm (partitionPerm n g i)).val := by
  rw [weave_packed z x hc i.isLt]
  change (packed n f x)[(partitionPerm n g i).val]?.getD z = _
  rw [packed_at]
  rfl

/-! ## Sequential expansion -/

/-- Each destination consumes from just one stream. Use an empty second
stream for padding, or the rejected elements for a full permutation. -/
def expand (z : A) (g : ℕ → Bool) : List ℕ → List A → List A → List A
  | [], _, _ => []
  | a :: l, xs, ys =>
    if g a then xs.head?.getD z :: expand z g l xs.tail ys
    else ys.head?.getD z :: expand z g l xs ys.tail

@[simp] theorem expand_length (z : A) (g : ℕ → Bool) (l : List ℕ) (xs ys : List A) :
    (expand z g l xs ys).length = l.length := by
  induction l generalizing xs ys with
  | nil => rfl
  | cons a l ih => cases h : g a <;> simp [expand, h, ih]

/-- Exact residual streams, including underflow. -/
theorem expand_append (z : A) (g : ℕ → Bool) (l r : List ℕ) (xs ys : List A) :
    expand z g (l ++ r) xs ys = expand z g l xs ys ++
      expand z g r (xs.drop (l.filter g).length) (ys.drop (l.filter (other g)).length) := by
  induction l generalizing xs ys with
  | nil => simp [expand]
  | cons a l ih =>
    cases h : g a <;>
      simp [expand, h, other, ih, ← List.drop_one, List.drop_drop, Nat.add_comm 1]

theorem expand_at (z : A) (g : ℕ → Bool) (xs ys : List A) (hi : i < n) :
    (expand z g (List.range n) xs ys)[i]? =
      some (if g i then xs[rank g i]?.getD z else ys[rank (other g) i]?.getD z) := by
  rw [show n = i + 1 + (n - (i + 1)) by omega, List.range_add, List.range_succ,
    List.append_assoc, expand_append, List.getElem?_append_right (by simp)]
  cases h : g i <;> simp [expand, h, rank, List.head?_drop]

private theorem range_ext {l : List A} {x : ℕ → A} (hl : l.length = n)
    (he : ∀ j < n, l[j]? = some (x j)) : l = (List.range n).map x := by
  apply List.ext_getElem?
  intro j
  by_cases h : j < n
  · rw [he j h, List.getElem?_map, List.getElem?_range h]
    rfl
  · rw [List.getElem?_eq_none_iff.mpr (by omega), List.getElem?_eq_none_iff.mpr (by simp; omega)]

theorem expand_route (z : A) (n : ℕ) (f g : ℕ → Bool) (x : ℕ → A) :
    expand z g (List.range n) (picked n f x) [] = (List.range n).map (route z n f g x) := by
  apply range_ext (by simp)
  intro j hj
  rw [expand_at z g _ _ hj]
  simp [route]

theorem expand_weave (z : A) (n : ℕ) (f g : ℕ → Bool) (x : ℕ → A) :
    expand z g (List.range n) (picked n f x) (picked n (other f) x) =
      (List.range n).map (weave z n f g x) := by
  apply range_ext (by simp)
  intro j hj
  rw [expand_at z g _ _ hj]
  cases h : g j <;> simp [weave, route, other, h]

/-! ## Exchanging two halves selected by a runtime bit -/

def mask (d : ℕ) (b : Bool) (u : ℕ) := decide (u.testBit d = b)

@[simp] theorem mask_eq : mask d b i = true ↔ i.testBit d = b := by simp [mask]

theorem toggle_matching (hd : d < R) (b : Bool) :
    Matching (2^R) (mask d (!b)) (mask d b) (fun u => u ^^^ 2^d) := by
  constructor
  · intro i hi hg
    exact ⟨BitStage.flip_lt hd hi, by simp [Nat.testBit_xor, mask_eq.mp hg]⟩
  · intro j hj hf
    exact ⟨_, BitStage.flip_lt hd hj, by simp [Nat.testBit_xor, mask_eq.mp hf],
      Nat.xor_xor_cancel_right _ _⟩
  · intro i _ hi j _ hj hij
    have li := mask_eq.mp hi
    have lj := mask_eq.mp hj
    cases b with
    | false => rw [BitStage.flip_up li, BitStage.flip_up lj]; omega
    | true =>
      have := BitStage.flip_down li
      have := BitStage.flip_down lj
      omega

theorem route_toggle (z : A) (x : ℕ → A) (hd : d < R) (hi : i < 2^R)
    (hg : mask d b i = true) :
    route z (2^R) (mask d (!b)) (mask d b) x i = x (i ^^^ 2^d) :=
  (toggle_matching hd b).route_eq z x hi hg

theorem other_mask (d : ℕ) (b : Bool) : other (mask d b) = mask d (!b) := by
  funext i
  cases b <;> cases h : i.testBit d <;> simp [other, mask, h]

theorem mask_count (hd : d < R) (b : Bool) : rank (mask d b) (2^R) = 2^R / 2 := by
  have h := rank_add_other (2^R) (mask d b)
  rw [other_mask, ← (toggle_matching hd b).count_eq] at h
  omega

theorem weave_toggle (z : A) (x : ℕ → A) (hd : d < R) (hi : i < 2^R) (b : Bool) :
    weave z (2^R) (mask d (!b)) (mask d b) x i = x (i ^^^ 2^d) := by
  unfold weave
  split
  · exact route_toggle z x hd hi (by assumption)
  · rename_i h
    rw [other_mask, other_mask]
    apply route_toggle z x hd hi
    rw [← other_mask]
    simp [other, h]

/-- Stable exchange followed by a pointwise enable realizes a gated edge. -/
theorem switch_eq [Zero A] (z : A) (x : ℕ → A) (hd : d < R) (hi : i < 2^R)
    (gate : ℕ → Bool) :
    FlatPass.switch (2^R) d gate x i =
      if gate i then weave z (2^R) (mask d false) (mask d true) x i else x i := by
  rw [FlatPass.switch, CoeffFFT.tab_at _ _ hi]
  have ht := weave_toggle z x hd hi true
  rw [Bool.not_true] at ht
  rw [ht]
  rfl

open SigabaNeo Cslib Dim

variable {D : Dims}

/-- Keep the source half in place and expand its stream into the other half. -/
theorem broadcast_eq (z : ZMod D.q) (x : Mem D) (b : Bool) (hd : k+w < R) (hi : i < 2^R) :
    MergeScan.broadcast (2^R) w k b x i =
      if mask (k+w) b i then x i
      else route z (2^R) (mask (k+w) b) (mask (k+w) (!b)) x i := by
  rw [MergeScan.broadcast_at _ _ hi]
  cases b <;> cases h : i.testBit (k+w) <;>
    simp only [mask_eq, h, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
      Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false]
  · exact (route_toggle (b := true) z x hd hi (mask_eq.mpr h)).symm
  · exact (route_toggle (b := false) z x hd hi (mask_eq.mpr h)).symm

theorem broadcast_false (z : ZMod D.q) (x : Mem D) (hd : k+w < R) (hi : i < 2^R) :
    MergeScan.broadcast (2^R) w k false x i =
      if i.testBit (k+w) then route z (2^R) (mask (k+w) false) (mask (k+w) true) x i
      else x i := by
  rw [broadcast_eq z x false hd hi]
  cases h : i.testBit (k+w) <;> simp [h]

theorem broadcast_true (z : ZMod D.q) (x : Mem D) (hd : k+w < R) (hi : i < 2^R) :
    MergeScan.broadcast (2^R) w k true x i =
      if i.testBit (k+w) then x i
      else route z (2^R) (mask (k+w) true) (mask (k+w) false) x i := by
  rw [broadcast_eq z x true hd hi]
  cases h : i.testBit (k+w) <;> simp [h]

/-! ## Independent rotations of whole rows with two streams -/

/-- It suffices for a permutation to be increasing separately on each
destination class. No global order between the two classes is required. -/
theorem weave_eq (z : A) (x : ℕ → A) (hi : i < n)
    (maps : ∀ a < n, p a < n ∧ f (p a) = g a)
    (onto : ∀ a < n, ∃ c < n, p c = a)
    (mono : ∀ a < n, ∀ c < n, g a = g c → a < c → p a < p c) :
    weave z n f g x i = x (p i) := by
  have part (q : Bool → Bool) (hq : Function.Injective q) :
      Matching n (q ∘ f) (q ∘ g) p := by
    constructor
    · intro a ha hg
      exact ⟨(maps a ha).1, by simpa only [Function.comp_apply, (maps a ha).2] using hg⟩
    · intro a ha hf
      obtain ⟨c, hc, rfl⟩ := onto a ha
      exact ⟨c, hc, by simpa only [Function.comp_apply, (maps c hc).2] using hf, rfl⟩
    · intro a ha hga c hc hgc
      exact mono a ha c hc (hq (hga.trans hgc.symm))
  unfold weave
  split
  · exact (part id Function.injective_id).route_eq z x hi (by assumption)
  · rename_i h
    have hinj : Function.Injective Bool.not := by
      intro a c
      cases a <;> cases c <;> simp
    exact (part Bool.not hinj).route_eq z x hi (show other g i = true by simp [other, h])

variable {m rows : ℕ}

/-- For a left rotation by s, match the suffix starting at s to the
prefix ending just before m-s. The complementary streams handle wrap. -/
def suffix (m : ℕ) (δ : ℕ → ℕ) (a : ℕ) := decide (δ (a / m) % m ≤ a % m)
def prefixMask (m : ℕ) (δ : ℕ → ℕ) (a : ℕ) := decide (a % m + δ (a / m) % m < m)
def shifted (m : ℕ) (δ : ℕ → ℕ) (a : ℕ) := a / m * m + (a % m + δ (a / m) % m) % m

private theorem split_row (hm : 0 < m) (r : ℕ) (hc : i < m) :
    (r*m+i)/m = r ∧ (r*m+i)%m = i := by
  rw [Nat.mul_comm r, Nat.mul_add_div hm, Nat.div_eq_of_lt hc, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hc, Nat.add_zero]
  exact ⟨rfl, rfl⟩

private theorem shifted_row (hm : 0 < m) (δ : ℕ → ℕ) (a : ℕ) :
    shifted m δ a / m = a / m ∧ suffix m δ (shifted m δ a) = prefixMask m δ a := by
  have h := split_row hm (a/m) (Nat.mod_lt (a%m + δ (a/m)%m) hm)
  refine ⟨h.1, ?_⟩
  unfold suffix prefixMask shifted
  rw [h.1, h.2]
  have := Nat.mod_lt a hm
  have := Nat.mod_lt (δ (a/m)) hm
  by_cases ht : a%m + δ (a/m)%m < m
  · rw [Nat.mod_eq_of_lt ht]
    simp [ht]
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ a%m + δ (a/m)%m),
      Nat.mod_eq_of_lt (by omega : a%m + δ (a/m)%m - m < m)]
    simp only [decide_eq_decide]
    omega

private theorem shifted_onto (hm : 0 < m) (δ : ℕ → ℕ) (ha : i < rows*m) :
    ∃ c < rows*m, shifted m δ c = i := by
  let s := δ (i/m) % m
  let c := (i%m + (m-s)) % m
  have h := split_row hm (i/m) (Nat.mod_lt (i%m + (m-s)) hm)
  have he : (c+s)%m = i%m := by
    unfold c
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel (Nat.mod_lt _ hm).le,
      Nat.add_mod_right, Nat.mod_mod]
  refine ⟨i/m*m+c, ?_, ?_⟩
  · rw [← Nat.div_lt_iff_lt_mul hm, h.1]
    exact (Nat.div_lt_iff_lt_mul hm).mpr ha
  · rw [shifted, h.1, h.2]
    change i/m*m + (c+s)%m = i
    rw [he, Nat.div_add_mod']

private theorem shifted_mono (hm : 0 < m) (δ : ℕ → ℕ)
    (he : prefixMask m δ i = prefixMask m δ j) (hij : i < j) :
    shifted m δ i < shifted m δ j := by
  rcases (show i/m ≤ j/m from Nat.div_le_div_right hij.le).eq_or_lt with h | h
  · have hj := Nat.div_add_mod' j m
    have hi := Nat.div_add_mod' i m
    rw [h] at hi
    unfold shifted
    unfold prefixMask at he
    rw [h] at he ⊢
    apply Nat.add_lt_add_left
    have := Nat.mod_lt j hm
    have := Nat.mod_lt (δ (j/m)) hm
    by_cases ht : j%m + δ (j/m)%m < m
    · rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (by omega : i%m + δ (j/m)%m < m)]
      omega
    · have hs : m ≤ i%m + δ (j/m)%m := by
        simp [ht] at he
        omega
      rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_sub_mod (Nat.le_of_not_gt ht),
        Nat.mod_eq_of_lt (by omega : i%m + δ (j/m)%m - m < m),
        Nat.mod_eq_of_lt (by omega : j%m + δ (j/m)%m - m < m)]
      omega
  · by_contra! hn
    have hh : shifted m δ j / m ≤ shifted m δ i / m := Nat.div_le_div_right hn
    rw [(shifted_row hm δ j).1, (shifted_row hm δ i).1] at hh
    omega

theorem weave_rows (z : A) (x : ℕ → A) (δ : ℕ → ℕ) (hi : i < rows*m) :
    weave z (rows*m) (suffix m δ) (prefixMask m δ) x i = x (shifted m δ i) := by
  have hm := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
  apply weave_eq z x hi
  · intro a ha
    obtain ⟨h, he⟩ := shifted_row hm δ a
    rw [← Nat.div_lt_iff_lt_mul hm, h]
    exact ⟨(Nat.div_lt_iff_lt_mul hm).mpr ha, he⟩
  · exact fun _ ha => shifted_onto hm δ ha
  · exact fun _ _ _ _ => shifted_mono hm δ

theorem weave_ascending (z : A) (x : ℕ → A) (δ : RotatePlanes.Shifts) (hi : i < rows*2^w) :
    weave z (rows*2^w) (suffix (2^w) δ) (prefixMask (2^w) δ) x i =
      RotatePlanes.run w δ (List.range w) x i := by
  rw [weave_rows z x δ hi, shifted, Nat.add_mod_mod, RotatePlanes.read_path]
  apply congrArg x
  have h := RotatePlanes.path_eq w δ (i / 2^w) (i % 2^w) (Nat.mod_lt _ (Nat.two_pow_pos w))
  rw [Nat.div_add_mod'] at h
  exact h.symm

def backward (m : ℕ) (δ : ℕ → ℕ) (r : ℕ) := m - δ r % m

theorem weave_descending (z : A) (x : ℕ → A) (δ : RotatePlanes.Shifts) (hi : i < rows*2^w) :
    let back := backward (2^w) δ
    weave z (rows*2^w) (suffix (2^w) back) (prefixMask (2^w) back) x i =
      RotatePlanes.run w δ (List.range w).reverse x i := by
  dsimp only
  rw [weave_rows z x _ hi, shifted, Nat.add_mod_mod]
  have h := RotatePlanes.descending_read w δ x (i / 2^w) (i % 2^w)
    (Nat.mod_lt _ (Nat.two_pow_pos w))
  rw [Nat.div_add_mod'] at h
  exact h.symm

/-! ## The data output of a merge -/

private theorem reflect_shift (s : ℕ) (hi : i < m) :
    m-1-((m-1-i+s)%m) = (i+(m-s%m))%m := by
  rw [← Nat.add_mod_mod (m-1-i) s m]
  have := Nat.mod_lt s (by omega : 0 < m)
  by_cases h : i < s%m
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ m-1-i+s%m),
      Nat.mod_eq_of_lt (by omega : m-1-i+s%m-m < m),
      Nat.mod_eq_of_lt (by omega : i+(m-s%m) < m)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : m-1-i+s%m < m),
      Nat.mod_eq_sub_mod (by omega : m ≤ i+(m-s%m)),
      Nat.mod_eq_of_lt (by omega : i+(m-s%m)-m < m)]
    omega

def twiddleShift (w h base : ℕ) (inv : Bool) : RotatePlanes.Shifts :=
  let δ := RotatePlanes.shifts (w-h) base h
  if inv then δ else backward (2^w) δ

open RotatePlanes in
private theorem stream_column (z : A) (x : ℕ → A) (inv : Bool) (base r : ℕ)
    {h : ℕ} (hw : h ≤ w) (hi : i < 2^w) (hn : r*2^w+i < rows*2^w) :
    (stream w (rows*2^w) (w-h) base inv z x h).2 (r*2^w+i) =
      x (r*2^w+(i+twiddleShift w h base inv r)%2^w) := by
  have he := (stream_spec w rows base (Nat.sub_add_cancel hw).le inv z x _ hn).2
  change _ = applyMasks (butterfly w base h true) (fun j => x (reflect w inv j))
    (reflect w inv (r*2^w+i)) at he
  rw [he, butterfly_eq w base hw, order, ite_eq_left rfl]
  cases inv
  · rw [reflect_at w r i hi, ascending _ _ _ r _ (by omega)]
    rw [reflect_at w r _ (Nat.mod_lt _ (Nat.two_pow_pos w)), reflect_shift _ hi]
    rfl
  · exact ascending w (shifts (w-h) base h) x r i hi

/-- Two stable streams give the entire rotation for any frequency field. -/
theorem weave_stream (z pad : A) (x : ℕ → A) (inv : Bool) (base : ℕ)
    {h : ℕ} (hw : h ≤ w) (hi : i < rows*2^w) :
    let δ := twiddleShift w h base inv
    weave z (rows*2^w) (suffix (2^w) δ) (prefixMask (2^w) δ) x i =
      (RotatePlanes.stream w (rows*2^w) (w-h) base inv pad x h).2 i := by
  dsimp only
  rw [weave_rows z x _ hi, shifted, Nat.add_mod_mod]
  have he := stream_column pad x inv base (i / 2^w) hw (Nat.mod_lt i (Nat.two_pow_pos w))
    (rows := rows) (by rwa [Nat.div_add_mod'])
  rw [Nat.div_add_mod'] at he
  exact he.symm

def fan (z : A) (n d : ℕ) (b : Bool) (x : ℕ → A) (a : ℕ) :=
  if mask d b a then x a else route z n (mask d b) (mask d (!b)) x a

/-- Broadcast both classes, rotate the odd copy, then add. The only data
movement in this expression is through stable selections and expansions. -/
def merge [Add A] (z : A) (n w k : ℕ) (x : ℕ → A) (a : ℕ) :=
  let δ := twiddleShift w (k+1) 0 false
  fan z n (k+w) false x a +
    weave z n (suffix (2^w) δ) (prefixMask (2^w) δ) (fan z n (k+w) true x) a

theorem merge_at (z : ZMod D.q) (x y : Mem D) (c : RotatePlanes.Plane)
    (hw : k+1 ≤ w) (hd : k+w < R) (hi : i < 2^R) :
    merge z (2^R) w k x i =
      (FlatPass.exec (FlatPass.merge (2^R) w k) ((c,x),y)).1.2 i := by
  let δ := twiddleShift w (k+1) 0 false
  have len : 2^(R-w)*2^w = 2^R := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hn : i < 2^(R-w)*2^w := by rwa [len]
  have hs := weave_stream z 0 (MergeScan.broadcast (2^R) w k true x) false 0 hw hn
  dsimp only at hs
  rw [len] at hs
  have ht := (shifted_row (Nat.two_pow_pos w) δ i).1
  have hj : shifted (2^w) δ i < 2^R := by
    rw [← len, ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), ht]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr hn
  have read (u : Mem D) :
      weave z (2^R) (suffix (2^w) δ) (prefixMask (2^w) δ) u i =
        u (shifted (2^w) δ i) := by
    rw [← len]
    exact weave_rows z u δ hn
  rw [MergeScan.merge_at c x y hi, ← hs, merge]
  rw [read, read, broadcast_eq z x false hd hi, broadcast_eq z x true hd hj]
  rfl

/-! ## List implementation of one merge -/

/-- Split data in lockstep with its address stream, retaining the order
within each half. -/
def streams (f : ℕ → Bool) (l : List ℕ) (xs : List A) : List A × List A :=
  let t := (l.zip xs).partition (fun a => f a.1)
  (t.1.map Prod.snd, t.2.map Prod.snd)

theorem streams_eq (n : ℕ) (f : ℕ → Bool) (x : ℕ → A) :
    streams f (List.range n) ((List.range n).map x) =
      (picked n f x, picked n (other f) x) := by
  have hz (l : List ℕ) : l.zip (l.map x) = l.map fun a => (a, x a) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simp only [streams, hz, List.partition_eq_filter_filter, List.filter_map, List.map_map]
  rfl

/-- A broadcast uses the same selected list twice, once at the original
addresses and once at the complementary addresses. -/
theorem expand_fan (z : A) (x : ℕ → A) (n d : ℕ) (b : Bool) :
    let s := picked n (mask d b) x
    expand z (mask d b) (List.range n) s s = (List.range n).map (fan z n d b x) := by
  dsimp only
  apply range_ext (by simp)
  intro j hj
  rw [expand_at z _ _ _ hj, other_mask]
  by_cases h : mask d b j = true
  · rw [ite_eq_left h, picked_at_rank x hj h, fan, ite_eq_left h]
    rfl
  · have h' : mask d (!b) j = true := by rw [← other_mask]; simp [other, h]
    rw [ite_eq_right h, fan, ite_eq_right h, route, ite_eq_left h']

/-- Two partitions, three expansions and a pointwise addition. No rank
computation or lookup in the input list is needed. -/
def mergeList [Add A] (z : A) (w k : ℕ) (xs : List A) : List A :=
  let l := List.range xs.length
  let even := mask (k+w) false
  let odd := mask (k+w) true
  let t := streams even l xs
  let left := expand z even l t.1 t.1
  let right := expand z odd l t.2 t.2
  let δ := twiddleShift w (k+1) 0 false
  let s := streams (suffix (2^w) δ) l right
  left.zipWith (· + ·) (expand z (prefixMask (2^w) δ) l s.1 s.2)

theorem mergeList_eq [Add A] (z : A) (x : ℕ → A) (n w k : ℕ) :
    mergeList z w k ((List.range n).map x) =
      (List.range n).map (merge z n w k x) := by
  have hz (l : List ℕ) (u v : ℕ → A) :
      (l.map u).zipWith (· + ·) (l.map v) = l.map (fun j => u j + v j) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simp only [mergeList, List.length_map, List.length_range, streams_eq, other_mask,
    Bool.not_false, expand_fan, expand_weave, hz]
  rfl

@[simp] theorem mergeList_length [Add A] (z : A) (w k : ℕ) (xs : List A) :
    (mergeList z w k xs).length = xs.length := by simp [mergeList]

@[simp] theorem mergeList_nil [Add A] (z : A) (w k : ℕ) :
    mergeList z w k [] = [] := List.eq_nil_of_length_eq_zero (mergeList_length z w k [])

theorem mergeList_correct (z : ZMod D.q) (x y : Mem D) (c : RotatePlanes.Plane)
    (hw : k+1 ≤ w) (hd : k+w < R) :
    mergeList z w k ((List.range (2^R)).map x) =
      (List.range (2^R)).map (FlatPass.exec (FlatPass.merge (2^R) w k) ((c,x),y)).1.2 := by
  rw [mergeList_eq]
  exact List.map_congr_left fun _ hi => merge_at z x y c hw hd (List.mem_range.mp hi)

/-- The complete sequence of active butterfly levels. -/
def levels [Add A] (z : A) (w n : ℕ) (xs : List A) :=
  (List.range n).foldl (fun ys k => mergeList z w k ys) xs

theorem levels_correct (z : ZMod D.q) (x y : Mem D) (c : RotatePlanes.Plane)
    (hw : n ≤ w) (fit : n+w ≤ R) :
    levels z w n ((List.range (2^R)).map x) =
      (List.range (2^R)).map
        (FlatPass.exec ((List.range n).flatMap (FlatPass.merge (2^R) w)) ((c,x),y)).1.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let s := FlatPass.exec ((List.range n).flatMap (FlatPass.merge (2^R) w)) ((c,x),y)
    have step : ∀ xs, levels z w (n+1) xs = mergeList z w n (levels z w n xs) := by
      simp [levels, List.range_succ]
    rw [step, ih (by omega) (by omega), List.range_succ, List.flatMap_append,
      List.flatMap_singleton, FlatPass.exec_append]
    exact mergeList_correct z s.1.2 s.2 s.1.1 hw (by omega)

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.StreamRoute
