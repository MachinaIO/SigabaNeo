import PE.ExpLUT.RunStripeTransfers
import PE.ExpLUT.SubGrid

/-!
# Convolution schedule with digit-interleaved products

Use the two existing outer transforms. Their result blocks are staged in
PX and PY. Only the normalized product travels back from PZ to x1.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

variable {D : Dims} {κ S : ℕ} {p a : Plan} {e : Env} {u : Units}
  {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
  {H : Handler m} {s : Bank D} {v w : Store} {σ : RB → ℕ → Rg D}

def Available (D : Dims) (a : Plan) (v : Store) := ∃ s : Bank D, Stored a s v

def Outside (v w : Store) : Prop :=
  ∀ z, (∀ b : RB, b.name ≠ z) → z ∉ scratchNames → w.lookup z = v.lookup z

theorem Available.keep (av : Available D a v)
    (h : ∀ z, (∀ b : RB, b.name ≠ z) → w.lookup z = v.lookup z) : Available D a w := by
  obtain ⟨s,hs⟩ := av
  exact ⟨s,fun z hz => (h z fun b he => rb_disjoint b (he.symm ▸ hz)).trans (hs z hz)⟩

theorem Frame.rep (h : Frame v w) (hr : Rep D κ v σ) : Rep D κ w σ :=
  fun b => (h _ (rb_disjoint b)).trans (hr b)

abbrev inner := SubGrid.fastPlan

structure Geometry (D : Dims) (κ : ℕ) (p a : Plan) (e : Env) : Prop where
  outer : Ready p D e
  inner : Params D a e
  n : e "n" = p.M
  count : Slots.count.eval κ e = p.T
  capacity : a.T < D.K
  bound : ∃ q : Plan, SubGrid.Timing a q e ∧ ∀ x : Rg D, cnorm x ≤ 16 →
    ∀ j < p.T, ∀ k i, zabs (forward a
      (diff p (forward p (Schoolbook.coeff x) j)) k i) < bias q.T

def ProductLaw (D : Dims) (p a : Plan) : Prop :=
  ∀ (x y : Rg D), cnorm x ≤ 16 → ∀ i < D.N,
    ((2 : ZMod D.q) ^ (D.K-1))^(p.l+1) *
      fold3 D.N (spread p (trans p true
        (nested D p a (Schoolbook.coeff x) (Schoolbook.coeff y)))) i =
      Schoolbook.coeff (x*y) i

theorem product_law {S : ℕ} (hS : 0 < S) (κ : ℕ) :
    ProductLaw (dims S κ) (altPlan S κ) (inner S κ) := by
  intro x y hx i hi
  have e := congrArg (fun z : Rg (dims S κ) => z.coeffs ⟨i,hi⟩) (SubGrid.product (κ := κ) hS rfl rfl x y hx)
  rw [altCoeff _ _ _ (by omega), if_pos hi, if_neg (by omega), sub_zero] at e
  exact e.trans (by rw [Schoolbook.coeff, dif_pos hi])

theorem front (r : Ready p D e) (f : Mem D) (x y : Mem D)
    (hx : Has f (56 * D.N) D.N x) (hy : Has f (57 * D.N) D.N y) :
    ∃ g, Steps D κ u e (beforePoint u) f g ∧ GridHas p g (8*D.N) (forward p x) ∧
      GridHas p g (16*D.N) (forward p y) ∧ g (60*D.N) = 0 := by
  have hlim := r.reserve
  have hN := D.N_pos
  have h8 := r.area
  have hW := r.width
  -- the persistent zero
  have e60 : (ix 60).eval κ e = 60 * D.N := by simp [ix, Index.eval, Size.eval, r.n]
  have s0 := Steps.cell (D := D) (κ := κ) (u := u) (a := .sub) (f := f)
    r.k e60 (by omega) e60 (by omega) e60 (by omega) (by intro h; cases h)
  set f0 := Function.update f (60 * D.N) (calcAt D .sub (f (60 * D.N)) (f (60 * D.N))) with hf0
  have f0z : f0 (60 * D.N) = 0 := by rw [hf0, Function.update_self, calcAt, sub_self]
  have f0e : ∀ c, c ≠ 60 * D.N → f0 c = f c := fun c hc => Function.update_of_ne hc _ _
  -- the first forward transform
  obtain ⟨f1, s1, g1, i1⟩ := altLoad (κ := κ) (u := u) r (Or.inl rfl) f0 x f0z
    (fun i hi => by rw [f0e _ (by omega)]; exact hx i hi)
  obtain ⟨f2, s2, g2, i2⟩ := altPass (κ := κ) (u := u) r false (src := 0) (dst := 8)
    (by omega) (by omega) rfl rfl (by omega) f1 (chunk p x) (by simpa using g1)
    (by rw [i1 _ (by omega), f0z])
  -- the second forward transform
  obtain ⟨f3, s3, g3, i3⟩ := altLoad (κ := κ) (u := u) r (Or.inr rfl) f2 y
    (by rw [i2 _ (by omega) (by omega), i1 _ (by omega), f0z])
    (fun i hi => by rw [i2 _ (by omega) (by omega), i1 _ (by omega), f0e _ (by omega)];
                    exact hy i hi)
  obtain ⟨f4, s4, g4, i4⟩ := altPass (κ := κ) (u := u) r false (src := 0) (dst := 16)
    (by omega) (by omega) rfl rfl (by omega) f3 (chunk p y) (by simpa using g3)
    (by rw [i3 _ (by omega), i2 _ (by omega) (by omega), i1 _ (by omega), f0z])
  have gx : GridHas p f4 (8 * D.N) (trans p false (chunk p x)) := by
    intro k hk t ht
    have := altSlot_bound r hk ht
    rw [i4 _ (by omega) (by omega), i3 _ (by omega)]
    exact g2 k hk t ht
  refine ⟨f4,?_,gx,g4,?_⟩
  · exact Steps.append (Steps.append (Steps.append (Steps.append s0 s1) s2) s3) s4
  · rw [i4 _ (by omega) (by omega), i3 _ (by omega),i2 _ (by omega) (by omega),
      i1 _ (by omega),f0z]

def streamedProduct : List Node :=
  [toLocal "PX" 8,toLocal "PY" 16,toUnit,SubGrid.points,toOuter]

def fullSchedule (u : Units) : List Node := beforePoint u ++ streamedProduct ++ afterPoint u

def TransferSpec : Prop :=
  ∀ {D : Dims} {κ S : ℕ} {p a : Plan} {e : Env} {σ : RB → ℕ → Rg D}
    {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
    {H : Handler m} {v : Store} {f : Mem D} {x y : Rg D},
    BuffersOK S → Geometry D κ p a e → H.coins 0 = pure [] → Available D a v →
    Rep D κ v (storeX D σ f) → σ .one 0 = 1 → cnorm x ≤ 16 →
    GridHas p f (8*D.N) (forward p (Schoolbook.coeff x)) →
    GridHas p f (16*D.N) (forward p (Schoolbook.coeff y)) →
    ∃ w g, (Node.runAll (explutCircuit S) κ H streamedProduct e v : m Store) = pure w ∧
      Rep D κ w (storeX D σ g) ∧ GridHas p g (24*D.N) (nested D p a (Schoolbook.coeff x) (Schoolbook.coeff y)) ∧
      g (60*D.N) = f (60*D.N) ∧ Available D a w ∧ Outside v w

theorem transfers (load : ImportSpec) (unit : UnitSpec) (save : ExportSpec) :
    TransferSpec := by
  intro D κ S p a e σ m _ _ _ _ H v f x y hb hp hc av hr ho hshort hx hy
  obtain ⟨s,hs⟩ := av
  obtain ⟨w₁,r₁,h₁,l₁⟩ := load (H := H) (b := "PX") (base := 8) hb hp.outer
    (by decide) (by decide) hs hr
  obtain ⟨w₂,r₂,h₂,l₂⟩ := load (H := H) (b := "PY") (base := 16) hb hp.outer
    (by decide) (by decide) h₁ (l₁.rep hr)
  obtain ⟨w₃,r₃,h₃,l₃⟩ := unit (H := H) hb hp.inner.k h₂ ((l₁.trans l₂).rep hr)
    (by simp [storeX,ho])
  obtain ⟨q,timing,small⟩ := hp.bound
  have res := SubGrid.run_points (κ := κ) (s := put (Function.update (Function.update s "PX"
    (fun i => f (8*D.N+i))) "PY" (fun i => f (16*D.N+i))) "U" 0 1)
    (x := Schoolbook.coeff x) (y := Schoolbook.coeff y) hp.inner timing hp.capacity
    (small x hshort) hp.n hp.count hp.outer.area (by simp [put])
    (by intro j hj i hi; simpa [put,add_assoc] using hx j hj i hi)
    (by intro j hj i hi; simpa [put,add_assoc] using hy j hj i hi)
  obtain ⟨t,rt,ht⟩ := res
  obtain ⟨w₄,r₄,h₄,l₄⟩ := lower_runs copy_bank (binary_bank read_bank write_bank)
    (digit_bank read_bank write_bank) (select_bank read_bank write_bank)
    hb hc rt hp.inner.k SubGrid.points_width w₃ h₃
  have lk := ((l₁.trans l₂).trans l₃).trans l₄
  obtain ⟨w,g,r₅,h₅,hg,hz,l₅⟩ := save (S := S) (H := H) hp.outer h₄ (lk.rep hr)
  refine ⟨w,g,?_,h₅,?_,hz,⟨t,?_⟩,?_⟩
  · simp only [streamedProduct,Node.runAll_cons,Node.runAll_nil,r₁,r₂,r₃,r₄,r₅,
      LawfulFailure.pure_eq,pure_bind]
  · intro j hj i hi
    have h := altSlot_bound hp.outer hj hi
    rw [add_assoc,hg _ (by omega)]
    simpa using ht j hj i hi
  · intro b hb'
    rw [l₅ _ (by rintro rfl; revert hb'; decide),h₄ _ hb']
  · intro b hn hs'
    rw [l₅ _ (Ne.symm (hn .x1)),lk _ hs']

theorem schedule_run (move : TransferSpec) (back : InverseSpec)
    (hb : BuffersOK S) (hp : Geometry D κ p a e) (law : ProductLaw D p a)
    (hc : H.coins 0 = pure []) (hu : altUnitsGood D u)
    (f : Mem D) (x y : Rg D) (hx : Has f (56 * D.N) D.N (Schoolbook.coeff x))
    (hy : Has f (57 * D.N) D.N (Schoolbook.coeff y)) (hshort : cnorm x ≤ 16)
    (v : Store) (σ : RB → ℕ → Rg D) (hr : Rep D κ v (storeX D σ f))
    (hav : Available D a v) (ho : σ .one 0 = 1) :
    ∃ w g, (Node.runAll (explutCircuit S) κ H (fullSchedule u) e v : m Store) = pure w ∧
      Rep D κ w (storeX D σ g) ∧ Has g (52 * D.N) D.N (Schoolbook.coeff (x*y)) ∧
      Available D a w ∧ Outside v w := by
  obtain ⟨g₁,k₁,fx,fy,z₁⟩ := front (κ := κ) (u := u) hp.outer f _ _ hx hy
  obtain ⟨v₁,r₁,h₁,l₁⟩ := altLower (S := S) hc hu k₁ v σ hr
  obtain ⟨v₂,g₂,r₂,h₂,mul,z₂,av,l₂⟩ := move (x := x) (y := y) (σ := σ) (f := g₁)
    hb hp hc (hav.keep l₁) h₁ ho hshort fx fy
  obtain ⟨g,k₃,hg⟩ := back (κ := κ) (u := u) hp.outer mul (z₂.trans z₁)
  obtain ⟨w,r₃,h₃,l₃⟩ := altLower (S := S) hc hu k₃ v₂ σ h₂
  refine ⟨w,g,?_,h₃,fun i hi => (hg i hi).trans (law x y hshort i hi),av.keep l₃,?_⟩
  · simp only [fullSchedule,Node.runAll_append,r₁,r₂,r₃,LawfulFailure.pure_eq,pure_bind]
  · intro b hn hs
    rw [l₃ b hn,l₂ b hn hs,l₁ b hn]
