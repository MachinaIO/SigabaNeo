import SigabaNeoStd.GPU.PTX.Block.Paint

/-! # Several word writes per thread

A thread's writes are applied in program order, even if they overlap.
Different threads must have disjoint outputs and cannot read one another's
output. These conditions suffice for every interleaving of the grid.
-/

namespace PtxSym.Block.Word

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec Scalar

structure Edit where
  slot : ℕ
  start : ℕ
  width : ℕ
  val : ℕ

def Edit.apply (e : Edit) (m : Mem) := put m e.slot e.start e.width e.val

def Edit.covers (e : Edit) := bytes e.slot e.start e.width

def touches (es : List Edit) (l : Loc) := ∃ e ∈ es, e.covers l

def patch (m : Mem) (es : List Edit) := es.foldl (fun v e => e.apply v) m

def scatter (m : Mem) (n : ℕ) (f : ℕ → List Edit) :=
  patch m ((List.range n).flatMap f)

variable {M N : Mem} {l : Loc} {es : List Edit} {n i : ℕ} {f : ℕ → List Edit}

theorem patch_miss (miss : ¬touches es l) : patch M es l = M l := by
  induction es generalizing M with
  | nil => rfl
  | cons e tail ih =>
    change patch (e.apply M) tail l = _
    rw [ih (fun ⟨a,h,m⟩ => miss ⟨a,List.mem_cons_of_mem _ h,m⟩)]
    exact (frame l (fun hl => miss ⟨e,List.mem_cons_self,hl⟩)).symm


theorem param_patch (es : List Edit) (hl : Param l) : patch M es l = M l := by
  apply patch_miss
  rintro ⟨e,_,i,_,rfl⟩
  rcases hl with ⟨name,j,h⟩
  contradiction

theorem load_param {e : Env Reg Loc} {R : Loc → Prop} {w a v : ℕ}
    (h : Load e Param M (.sp .param) w a v) (allow : ∀ l, Param l → R l)
    (es : List Edit) : Load e R (patch M es) (.sp .param) w a v := by
  obtain ⟨ls,loc,len,perm,bound,mem⟩ := h
  refine ⟨_,loc,len,fun l hl => allow l (perm l hl),bound,fun j l hl => ?_⟩
  rw [param_patch es (perm l (List.mem_of_getElem? hl)),mem j l hl]

theorem patch_congr (eq : M l = N l) : patch M es l = patch N es l := by
  induction es generalizing M N with
  | nil => exact eq
  | cons e tail ih =>
    apply ih (M:=e.apply M) (N:=e.apply N)
    by_cases h : e.covers l
    · obtain ⟨j,hj,rfl⟩ := h
      rw [Edit.apply,Edit.apply,hit _ _ _ _ _ hj,hit _ _ _ _ _ hj]
    · exact (frame l h).symm.trans (eq.trans (frame l h))

theorem patch_ok (init : ContentsOK M) : ContentsOK (patch M es) := by
  induction es generalizing M with
  | nil => exact init
  | cons e tail ih =>
    apply ih (M:=e.apply M)
    intro k j
    by_cases h : e.covers (.heap k j)
    · obtain ⟨i,hi,eq⟩ := h
      obtain ⟨rfl,rfl⟩ := Loc.heap.inj eq
      rw [Edit.apply,hit _ _ _ _ _ hi]
      exact ⟨some ⟨_,Nat.mod_lt _ (by decide : 0 < 2^8)⟩,rfl⟩
    · obtain ⟨v,hv⟩ := init k j
      exact ⟨v,(frame _ h).symm.trans hv⟩

theorem scatter_miss (miss : ∀ i < n, ¬touches (f i) l) : scatter M n f l = M l := by
  apply patch_miss
  rintro ⟨e,h,atLoc⟩
  obtain ⟨i,lt,entry⟩ := List.mem_flatMap.mp h
  exact miss i (List.mem_range.mp lt) ⟨e,entry,atLoc⟩

theorem scatter_eq (hi : i < n)
    (disjoint : ∀ j < n, touches (f j) l → i = j) :
    scatter M n f l = patch M (f i) l := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    have eq : scatter M (n+1) f = patch (scatter M n f) (f n) := by
      simp [scatter,patch,List.range_succ]
    rw [eq]
    by_cases e : i = n
    · subst n
      exact patch_congr (scatter_miss (fun j hj h => (Nat.ne_of_gt hj) (disjoint j (by omega) h)))
    · rw [patch_miss (fun h => e (disjoint n (by omega) h))]
      exact ih (by omega) (fun j hj => disjoint j (by omega))

theorem scatter_at {e : Edit} (hi : i < n) (mem : e ∈ f i) (val : e.val < 2^(8*e.width))
    (unique : ∀ j < n, ∀ u ∈ f j, ∀ l, e.covers l → u.covers l → i = j ∧ e = u) :
    At (scatter M n f) e.slot e.start e.width e.val := by
  refine ⟨val,fun b hb => ?_⟩
  let l := Loc.heap e.slot (e.start+b)
  have here : e.covers l := ⟨b,hb,rfl⟩
  rw [scatter_eq hi (l:=l) (by
    rintro j hj ⟨u,hu,h⟩
    exact (unique j hj u hu l here h).1)]
  have alone : ∀ u ∈ f i, u.covers l → e = u := fun u hu h => (unique i hi u hu l here h).2
  obtain ⟨xs,ys,eq⟩ := List.append_of_mem mem
  rw [eq] at alone ⊢
  change patch _ _ l = _
  simp only [patch,List.foldl_append,List.foldl_cons]
  suffices ∀ (us : List Edit) (m : Mem), (∀ u ∈ us, u.covers l → e = u) →
      m l = .num (bits e.val (8*b) 8) → patch m us l = .num (bits e.val (8*b) 8) by
    exact this ys _ (fun u hu => alone u (by simp [hu])) (hit _ _ _ _ _ hb)
  intro us
  induction us with
  | nil => exact fun _ _ h => h
  | cons x xs ih =>
    intro m all v
    apply ih (x.apply m) (fun u hu => all u (List.mem_cons_of_mem _ hu))
    by_cases h : x.covers l
    · have eq := all _ List.mem_cons_self h
      subst x
      exact hit _ _ _ _ _ hb
    · exact (frame l h).symm.trans v

variable {T : Type} [Fintype T] {P : Machine T} {C : List PInstr} {idx : T → ℕ}
  {extra : T → Loc → Prop} {outputs : ℕ}

def ownsList (idx : T → ℕ) (n : ℕ) (f : ℕ → List Edit) (t : T) (l : Loc) :=
  idx t < n ∧ touches (f (idx t)) l

theorem scatter_grid (code : ∀ t, (P.env t).code = C) (free : independent C)
    (allowed : ∀ i < n, ∀ e ∈ f i, isWritableAllocIdx outputs e.slot = true)
    (cover : ∀ i < n, ∃ t, idx t = i)
    (unique : ∀ t u, idx t = idx u → t = u)
    (exclusive : ∀ i < n, ∀ j < n, ∀ l, touches (f i) l → touches (f j) l → i = j)
    (separate : ∀ i < n, ∀ t l, touches (f i) l → extra t l → False)
    (active : ∀ t, idx t < n →
      Retired P t (fun l => extra t l ∨ ownsList idx n f t l) (ownsList idx n f t)
        P.init (P.env t).start (patch P.init (f (idx t))))
    (inactive : ∀ t, n ≤ idx t →
      Retired P t (fun l => extra t l ∨ ownsList idx n f t l) (ownsList idx n f t)
        P.init (P.env t).start P.init) :
    Total P outputs (fun x => Ended P x ∧ x.mem = scatter P.init n f) (initial P) := by
  refine Segment.grid (read:=fun t l => extra t l ∨ ownsList idx n f t l)
    (write:=ownsList idx n f) code free ?_ (fun _ _ => Or.inr) ?_ ?_ ?_
  · intro t
    by_cases ht : idx t < n
    · obtain ⟨s,h,pc,safe⟩ := active t ht
      exact ⟨_,s,h,⟨pc.trans (congrArg List.length (code t)),safe⟩,
        fun l hl => (scatter_eq ht (f:=f) (fun j hj => exclusive _ ht _ hj l hl.2)).symm⟩
    · obtain ⟨s,h,pc,safe⟩ := inactive t (Nat.le_of_not_lt ht)
      exact ⟨_,s,h,⟨pc.trans (congrArg List.length (code t)),safe⟩,fun _ hl => (ht hl.1).elim⟩
  · rintro t u l ⟨ht,wt⟩ (a|⟨hu,wu⟩)
    · exact (separate _ ht u l wt a).elim
    · exact unique t u (exclusive _ ht _ hu l wt wu)
  · rintro t _ ⟨hi,e,he,j,_,rfl⟩
    exact allowed _ hi _ he
  · intro l miss
    apply scatter_miss
    intro i hi
    obtain ⟨t,rfl⟩ := cover i hi
    exact fun h => miss t ⟨hi,h⟩

end PtxSym.Block.Word
