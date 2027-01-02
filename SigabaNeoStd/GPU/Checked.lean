import SigabaNeoStd.GPU.Controller

/-! Composing launch plans without losing the set of allowed images.
Membership is checked on every path, including continuations that depend on
the data produced by a launch. -/
namespace SigabaNeo.Hardware
set_option autoImplicit false

/-- The physical transport receives the image, actual call and tape through
the kernel interface. The denotational transport is used only in proofs. -/
structure Transport (M : Type → Type) where
  submit : ∀ {a : ℕ} {Γ Δ : List Fixed.Ty}, Kernel a Γ Δ → Fixed.Env Γ → ByteArray → M ByteArray

def Transport.model (M : Type → Type) [Monad M] : Transport M where
  submit k x b := pure (k.encode (k.run x b)).view

structure Checked (images : List Artifact) (α : Type) where
  plan : LaunchPlan α
  registered : plan.count (fun a => if a ∈ images then 0 else 1) = 0
  run : ∀ {M : Type → Type} [Monad M], Transport M → M α
  agreement : ∀ (M : Type → Type) [Monad M] [LawfulMonad M],
    run (.model M) = pure plan.eval

namespace Checked

variable {images : List Artifact} {α β : Type} {n : ℕ}

def value (p : Checked images α) := p.plan.eval

theorem executes (p : Checked images α) :
    p.plan.Executes (Id.run (p.run (.model Id))) := by
  rw [p.agreement]
  exact LaunchPlan.executes _

def pure (x : α) : Checked images α where
  plan := .pure x
  registered := by rw [LaunchPlan.count]
  run _ := Pure.pure x
  agreement _ := by intro _ _; rw [LaunchPlan.eval]

def map (p : Checked images α) (f : α → β) : Checked images β where
  plan := p.plan.map f
  registered := by rw [LaunchPlan.count_map,p.registered]
  run bus := f <$> p.run bus
  agreement _ := by intro _ _; simp only [p.agreement,map_pure,LaunchPlan.eval_map]

def bind (p : Checked images α) (f : α → Checked images β) : Checked images β where
  plan := p.plan.bind (fun x => (f x).plan)
  registered := by rw [LaunchPlan.count,p.registered,(f _).registered,Nat.zero_add]
  run bus := p.run bus >>= fun a => (f a).run bus
  agreement _ := by intro _ _; simp only [pure_bind,agreement,LaunchPlan.eval]

def batch (f : Fin n → Checked images α) : Checked images (Fin n → α) where
  plan := .batch (fun i => (f i).plan)
  registered := by rw [LaunchPlan.count]; exact Finset.sum_eq_zero (fun i _ => (f i).registered)
  run bus := do
    let v ← Vector.ofFnM fun i => (f i).run bus
    return fun i => v[i.val]
  agreement _ := by
    intro _ _
    simp only [agreement,Vector.ofFnM_pure,pure_bind,Vector.getElem_ofFn,LaunchPlan.eval]

@[simp] theorem value_pure (x : α) : (pure (images := images) x).value = x := by
  rw [value,pure,LaunchPlan.eval]

@[simp] theorem value_map (p : Checked images α) (f : α → β) :
    (p.map f).value = f p.value := LaunchPlan.eval_map _ _

@[simp] theorem value_bind (p : Checked images α) (f : α → Checked images β) :
    (p.bind f).value = (f p.value).value := by rw [value,bind,LaunchPlan.eval]; rfl

@[simp] theorem value_batch (f : Fin n → Checked images α) :
    (batch f).value = fun i => (f i).value := by rw [value,batch,LaunchPlan.eval]; rfl

@[simp] theorem count_map (w : Artifact → ℕ) (p : Checked images α) (f : α → β) :
    (p.map f).plan.count w = p.plan.count w := LaunchPlan.count_map _ _ _

@[simp] theorem count_bind (w : Artifact → ℕ) (p : Checked images α)
    (f : α → Checked images β) :
    (p.bind f).plan.count w = p.plan.count w + (f p.value).plan.count w := by
  rw [bind,LaunchPlan.count]; rfl

/-- A page is a nonempty contiguous piece of the input. The last page is
short when the length is not a multiple of the transfer size. -/
def pages : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, capacity => n/capacity+1

abbrev Page (n capacity : ℕ) := Fin (pages n capacity)

namespace Page
variable {n capacity : ℕ} (j : Page n capacity)

def start := j.val * capacity
def size := min capacity (n - start j)

theorem first (hc : 0 < capacity) : start j < n := by
  have h := j.isLt
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n =>
    change j.val < n/capacity+1 at h
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hc).mp (Nat.le_of_lt_succ h))

theorem positive (hc : 0 < capacity) : 0 < size j :=
  lt_min hc (Nat.sub_pos_of_lt (first j hc))

theorem limit : size j ≤ capacity := min_le_left _ _

theorem index (hc : 0 < capacity) {i : ℕ} (hi : i < size j) : start j + i < n := by
  have := first j hc
  have := hi.trans_le (min_le_right _ _)
  omega

end Page

namespace Page
variable {n capacity : ℕ}

def locate (_hc : 0 < capacity) (i : ℕ) (hi : i < n) : Page n capacity :=
  ⟨i/capacity, by
    cases n with
    | zero => omega
    | succ n => exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ hi))⟩

theorem place (hc : 0 < capacity) {i : ℕ} (hi : i < n) :
    start (locate hc i hi) + i%capacity = i := by
  exact Nat.div_add_mod' _ _

theorem remainder (hc : 0 < capacity) {i : ℕ} (hi : i < n) :
    i%capacity < size (locate hc i hi) := by
  have := place hc hi
  exact lt_min (Nat.mod_lt _ hc) (by omega)

theorem sum {α : Type} [AddCommMonoid α] (hc : 0 < capacity) (f : ℕ → α) :
    (∑ j : Page n capacity, ∑ i ∈ Finset.range (size j), f (start j + i)) =
      ∑ i ∈ Finset.range n, f i := by
  rw [Finset.sum_sigma' (σ := fun _ => ℕ)]
  refine Finset.sum_bij' (fun a _ => start a.1 + a.2)
    (fun i h => ⟨locate hc i (Finset.mem_range.mp h),i%capacity⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun a h => Finset.mem_range.mpr
      (index a.1 hc (Finset.mem_range.mp (Finset.mem_sigma.mp h).2))
  · exact fun i h => Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _,Finset.mem_range.mpr (remainder hc (Finset.mem_range.mp h))⟩
  · rintro ⟨j,i⟩ h
    have hi : i < capacity := (Finset.mem_range.mp (Finset.mem_sigma.mp h).2).trans_le (limit j)
    refine Sigma.ext (Fin.ext ?_) (heq_of_eq ?_)
    · change (j.val*capacity+i)/capacity = j.val
      rw [Nat.mul_comm,Nat.mul_add_div hc,Nat.div_eq_of_lt hi,Nat.add_zero]
    · change (j.val*capacity+i)%capacity = i
      rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  · exact fun i h => place hc (Finset.mem_range.mp h)

end Page

/-- Stitch the physical pages back into a single logical array. -/
def tabulate [Inhabited α] (n capacity : ℕ) (hc : 0 < capacity)
    (f : Page n capacity → Checked images (ℕ → α)) : Checked images (ℕ → α) :=
  (batch f).map fun a i => if hi : i < n then a (Page.locate hc i hi) (i%capacity) else default

theorem value_tabulate [Inhabited α] {n capacity : ℕ} {hc : 0 < capacity}
    {f : Page n capacity → Checked images (ℕ → α)} {v : ℕ → α}
    (h : ∀ j i, i < Page.size j → (f j).value i = v (Page.start j+i))
    {i : ℕ} (hi : i < n) : (tabulate n capacity hc f).value i = v i := by
  rw [tabulate,value_map,value_batch,dite_eq_left hi]
  dsimp only
  rw [h _ _ (Page.remainder hc hi),Page.place hc hi]

end Checked
end SigabaNeo.Hardware
