import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.White

/-!
# One ballot of 32 concurrent white lanes

`Gates.whiteRun` reads the white reserve one lane at a time. A ballot of the kernel reads
32 lanes at once: every lane computes its request from its own prefix, the tied lanes
take consecutive comparison triples in lane order, and the accepted values are compacted
in lane order. `feed_ballot` states that 32 sequential steps of `whiteRun` equal this
grouped description. The output may fill in the middle of a ballot. The later lanes of
that ballot still take their triples, so the reserve can still be exhausted, and their
values are dropped by `prepend`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Batch

open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric

variable {α : Type} {b n k t : ℕ}

/-- The number of indices below `i` at which the flag holds. -/
def rank (g : ℕ → Bool) (i : ℕ) : ℕ := ((List.range i).filter g).length

/-- Lane `i` needs a comparison triple. -/
def tied (r : ℕ → Request) (i : ℕ) : Bool := ((r i).result 0).2

/-- The answer of lane `i`, which takes the triple indexed by the earlier tied lanes. -/
def reply (r : ℕ → Request) (u : ℕ → Words64 3) (i : ℕ) : Option ℤ :=
  ((r i).result (u (rank (tied r) i))).1

/-- The accepted values of the first `j` lanes in lane order. -/
def valuesBelow (r : ℕ → Request) (u : ℕ → Words64 3) (j : ℕ) : List ℤ :=
  (List.range j).filterMap (reply r u)

/-- The number of triples taken by one ballot. -/
def need (r : ℕ → Request) : ℕ := rank (tied r) 32

/-- The accepted values of one ballot in lane order. -/
def values (r : ℕ → Request) (u : ℕ → Words64 3) : List ℤ := valuesBelow r u 32

/-- Fill the first coordinates from a list and the others from `rest`. Entries of the
list beyond `k` are dropped. -/
def prepend (zs : List ℤ) (rest : ZV (k - zs.length)) : ZV k :=
  fun i ↦ if h : i.val < zs.length then zs[i.val] else rest ⟨i.val - zs.length, by omega⟩

theorem prepend_append (zs zs' : List ℤ) (h : k - zs.length - zs'.length = k - (zs ++ zs').length)
    (y : ZV (k - (zs ++ zs').length)) :
    prepend zs (prepend zs' fun i ↦ y (Fin.cast h i)) = prepend (zs ++ zs') y := by
  funext i
  simp only [prepend]
  by_cases h1 : i.val < zs.length
  · rw [dite_eq_left h1, dite_eq_left (by rw [List.length_append]; omega),
      List.getElem_append_left h1]
  · rw [dite_eq_right h1]
    by_cases h2 : i.val - zs.length < zs'.length
    · rw [dite_eq_left h2, dite_eq_left (by rw [List.length_append]; omega),
        List.getElem_append_right (by omega)]
    · rw [dite_eq_right h2, dite_eq_right (by rw [List.length_append]; omega)]
      congr 1
      ext
      simp only [Fin.val_cast, List.length_append]
      omega

theorem rank_succ (g : ℕ → Bool) (i : ℕ) :
    rank g (i+1) = rank g i + if g i then 1 else 0 := by
  unfold rank
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : g i <;> simp [h]

theorem valuesBelow_succ (r : ℕ → Request) (u : ℕ → Words64 3) (j : ℕ) :
    valuesBelow r u (j+1) = valuesBelow r u j ++ (reply r u j).toList := by
  unfold valuesBelow
  rw [List.range_succ, List.filterMap_append]
  cases h : reply r u j <;> simp [h]

variable (hb : 2 ≤ b)

/-- The white run on the first `n` prefixes of `w` and the first `t` triples of `u`. -/
noncomputable def feed (w : ℕ → Words64 (stepWords (whiteHalf b))) (u : ℕ → Words64 3)
    (n k t : ℕ) (f : ZV k → α) : Option α :=
  Gates.whiteRun hb n k f t (fun i ↦ w i.val, fun i ↦ u i.val)

variable {hb} {w : ℕ → Words64 (stepWords (whiteHalf b))} {u : ℕ → Words64 3}

theorem feed_congr {k' : ℕ} (h : k = k') {f : ZV k → α} {f' : ZV k' → α}
    (hf : ∀ y : ZV k', f (fun i ↦ y (Fin.cast h i)) = f' y) :
    feed hb w u n k t f = feed hb w u n k' t f' := by
  subst h
  exact congrArg (feed hb w u n k t) (funext hf)

/-- Without prefixes the run succeeds only when no output is missing. -/
theorem feed_zero (f : ZV k → α) :
    feed hb w u 0 k t f = if k = 0 then some (f 0) else none :=
  Gates.whiteRun_zero hb f _

/-- A full output stops the run at every ballot boundary. -/
theorem feed_full (hn : n % 32 = 0) (f : ZV 0 → α) : feed hb w u n 0 t f = some (f 0) := by
  cases n with
  | zero => exact feed_zero f
  | succ n => rw [feed, Gates.whiteRun_succ, ite_eq_left ⟨rfl,hn⟩]

theorem after_eq (f : ZV k → α) (z : Option ℤ) :
    Gates.afterWhite hb n k f t z =
      Gates.whiteRun hb n (k - z.toList.length) (fun rest ↦ f (prepend z.toList rest)) t := by
  have e0 : ∀ rest : ZV k, prepend (k := k) [] rest = rest := fun rest ↦ by
    funext i
    simp [prepend]
  cases z with
  | none =>
    have : Gates.afterWhite hb n k f t none = Gates.whiteRun hb n k f t := by cases k <;> rfl
    rw [this]
    exact congrArg (fun g ↦ Gates.whiteRun hb n k g t)
      (funext fun rest ↦ (congrArg f (e0 rest)).symm)
  | some z =>
    cases k with
    | zero =>
      exact congrArg (fun g ↦ Gates.whiteRun hb n 0 g t)
        (funext fun rest ↦ congrArg f (funext fun i ↦ i.elim0))
    | succ k =>
      refine congrArg (fun g ↦ Gates.whiteRun hb n k g t)
        (funext fun rest ↦ congrArg f (funext fun i ↦ ?_))
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · simp [prepend]
      · simp [prepend]

/-- One lane of the run. -/
theorem feed_succ (f : ZV k → α) :
    feed hb w u (n+1) k t f =
      if k = 0 ∧ (n+1) % 32 = 0 then some (f 0)
      else match (whiteSlot hb).read (w 0) with
        | .now z => feed hb (fun i ↦ w (i+1)) u n (k - z.toList.length) t
            fun rest ↦ f (prepend z.toList rest)
        | .tie g => if t = 0 then none
            else feed hb (fun i ↦ w (i+1)) (fun i ↦ u (i+1)) n
              (k - (g (u 0)).toList.length) (t-1)
              fun rest ↦ f (prepend (g (u 0)).toList rest) := by
  rw [feed, Gates.whiteRun_succ]
  split
  · rfl
  · change Warp.issue ((whiteSlot hb).read (w 0)) _ t _ = _
    cases (whiteSlot hb).read (w 0) with
    | now z =>
      have : ∀ v, Warp.issue (.now z) (Gates.afterWhite hb n k f) t v =
          Gates.afterWhite hb n k f t z v := fun v ↦ by cases t <;> rfl
      rw [this, after_eq]
      rfl
    | tie g =>
      cases t with
      | zero => rfl
      | succ t =>
        change Gates.afterWhite hb n k f t (g (u 0)) _ = if t + 1 = 0 then none else _
        rw [ite_eq_right (Nat.succ_ne_zero t)]
        rw [after_eq]
        rfl

/-- The first `j` lanes, none of which may stop the run. -/
theorem feed_prefix {r : ℕ → Request} (j : ℕ) :
    ∀ (n k t : ℕ) (f : ZV k → α), (∀ i < j, r i = (whiteSlot hb).read (w i)) →
      (k = 0 → (n+j) % 32 ≠ 0) → (∀ m, n < m → m < n+j → m % 32 ≠ 0) →
      feed hb w u (n+j) k t f =
        if t < rank (tied r) j then none
        else feed hb (fun i ↦ w (j+i)) (fun i ↦ u (rank (tied r) j + i)) n
          (k - (valuesBelow r u j).length) (t - rank (tied r) j)
          fun rest ↦ f (prepend (valuesBelow r u j) rest) := by
  induction j with
  | zero =>
    intro n k t f _ _ _
    have e0 : ∀ rest : ZV k, prepend (k := k) [] rest = rest := fun rest ↦ by
      funext i
      simp [prepend]
    have hw : (fun i ↦ w (0+i)) = w := funext fun i ↦ by rw [Nat.zero_add]
    have hu : (fun i ↦ u (rank (tied r) 0 + i)) = u := funext fun i ↦ by simp [rank]
    rw [hw, hu, ite_eq_right (by simp [rank])]
    exact congrArg (feed hb w u n k t) (funext fun rest ↦ (congrArg f (e0 rest)).symm)
  | succ j ih =>
    intro n k t f hr hk hm
    rw [show n + (j+1) = (n+1) + j by omega,
      ih (n+1) k t f (fun i hi ↦ hr i (by omega)) (fun h ↦ by
        rw [show n+1+j = n+(j+1) by omega]; exact hk h)
      (fun m h1 h2 ↦ hm m (by omega) (by omega))]
    rw [rank_succ, valuesBelow_succ]
    by_cases ht : t < rank (tied r) j
    · rw [ite_eq_left ht, ite_eq_left (by omega)]
    rw [ite_eq_right ht, feed_succ, ite_eq_right (by
      rintro ⟨h1,h2⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · have : (valuesBelow r u 0).length = 0 := rfl
        exact hk (by omega) h2
      · exact hm (n+1) (by omega) (by omega) h2)]
    have hrj : (whiteSlot hb).read (w (j+0)) = r j := (hr j (by omega)).symm
    have hw : (fun i ↦ w (j+(i+1))) = fun i ↦ w (j+1+i) := funext fun i ↦ by
      rw [Nat.add_right_comm, Nat.add_assoc]
    simp only [hrj, hw]
    have hrep : reply r u j = ((r j).result (u (rank (tied r) j))).1 := rfl
    have htie : tied r j = ((r j).result 0).2 := rfl
    cases e : r j with
    | now z =>
      rw [e] at hrep htie
      change reply r u j = z at hrep
      change tied r j = false at htie
      rw [hrep, htie]
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [ite_eq_right ht]
      exact feed_congr (by rw [List.length_append]; omega) fun y ↦
        congrArg f (prepend_append _ _ _ y)
    | tie g =>
      rw [e] at hrep htie
      change reply r u j = g (u (rank (tied r) j)) at hrep
      change tied r j = true at htie
      rw [hrep, htie]
      simp only [ite_true, Nat.add_zero]
      by_cases h0 : t - rank (tied r) j = 0
      · rw [ite_eq_left h0, ite_eq_left (by omega)]
      rw [ite_eq_right h0, ite_eq_right (by omega),
        show t - rank (tied r) j - 1 = t - (rank (tied r) j + 1) from Nat.sub_sub _ _ _]
      have hu : (fun i ↦ u (rank (tied r) j + (i+1))) = fun i ↦ u (rank (tied r) j + 1 + i) :=
        funext fun i ↦ by rw [Nat.add_right_comm, Nat.add_assoc]
      rw [hu]
      exact feed_congr (by rw [List.length_append]; omega) fun y ↦
        congrArg f (prepend_append _ _ _ y)

/-- One ballot of 32 lanes. The tied lanes take the next `need r` triples in lane order
and the accepted values are compacted in lane order. -/
theorem feed_ballot {r : ℕ → Request} (hr : ∀ i < 32, r i = (whiteSlot hb).read (w i))
    (hk : 0 < k) (hn : n % 32 = 0) (f : ZV k → α) :
    feed hb w u (n+32) k t f =
      if t < need r then none
      else feed hb (fun i ↦ w (32+i)) (fun i ↦ u (need r + i)) n (k - (values r u).length)
        (t - need r) fun rest ↦ f (prepend (values r u) rest) :=
  feed_prefix 32 n k t f hr (fun h ↦ by omega) (fun m h1 h2 ↦ by omega)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Batch
