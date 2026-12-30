import Mathlib.Data.String.Basic
import SigabaNeoStd.Circuit.Asymptotic.Order
import SigabaNeoStd.Circuit.Asymptotic.Parameters

/-!
# Exact sparse sums with shared public parameters

A factor records its growth order, its ordinary bases and its named powers.
Only the latter two determine its value. The first controls comparisons between
different orders. Equal orders alone never identify two differently rounded
quantities.
-/

namespace SigabaNeo.Circuit.Asymptotic

open Filter

abbrev Factor := Monomial ×ₗ (Monomial ×ₗ Sparse String)
abbrev Key := Sparse Factor

namespace Factor

def make (order base : Monomial) (vars : Sparse String) : Factor :=
  toLex (order, toLex (base, vars))

abbrev order (x : Factor) := (ofLex x).1
abbrev base (x : Factor) := (ofLex (ofLex x).2).1
abbrev vars (x : Factor) := (ofLex (ofLex x).2).2

def combine (x y : Factor) : Factor :=
  make (merge (order x) (order y)) (merge (base x) (base y)) (merge (vars x) (vars y))

variable (p : NandParameters)

def eval (k : ℕ) (x : Factor) := product k (base x) * Sparse.prod (p.value k) (vars x)

theorem eval_combine (k : ℕ) (x y : Factor) :
    eval p k (combine x y) = eval p k x * eval p k y := by
  change product k (merge (base x) (base y)) *
    Sparse.prod (p.value k) (merge (vars x) (vars y)) = _
  rw [product_merge, Sparse.prod_merge]
  exact mul_mul_mul_comm ..

/-- The weight is both an upper and a lower estimate up to a constant. -/
def Accurate (x : Factor) : Prop :=
  Ordered (order x) ∧ ∃ c : ℕ, 0 < c ∧ ∀ᶠ k in atTop,
    eval p k x ≤ c * product k (order x) ∧ product k (order x) ≤ c * eval p k x

variable {p}

theorem Accurate.combine {x y : Factor} (hx : Accurate p x) (hy : Accurate p y) :
    Accurate p (combine x y) := by
  obtain ⟨ox, a, ha, hx⟩ := hx
  obtain ⟨oy, b, hb, hy⟩ := hy
  refine ⟨ox.merge oy, a*b, Nat.mul_pos ha hb, ?_⟩
  filter_upwards [hx, hy] with k hk hl
  rw [eval_combine, show order (Factor.combine x y) = merge (order x) (order y) from rfl,
    product_merge, mul_mul_mul_comm a b, mul_mul_mul_comm a b]
  exact ⟨Nat.mul_le_mul hk.1 hl.1, Nat.mul_le_mul hk.2 hl.2⟩

theorem Accurate.pos {x : Factor} (hx : Accurate p x) :
    ∀ᶠ k in atTop, 0 < eval p k x := by
  obtain ⟨_, c, _, hc⟩ := hx
  filter_upwards [hc, product_pos (order x)] with k hk hp
  by_contra! he
  have := hk.2
  rw [Nat.eq_zero_of_le_zero he, mul_zero] at this
  omega

theorem Accurate.smaller {x y : Factor} (hx : Accurate p x) (hy : Accurate p y)
    (h : order x < order y) (c : ℕ) : ∀ᶠ k in atTop, c * eval p k x < eval p k y := by
  obtain ⟨ox, a, _, hx⟩ := hx
  obtain ⟨oy, b, _, hy⟩ := hy
  filter_upwards [hx, hy, product_lt ox oy h (b * c * a)] with k hk hl hs
  apply Nat.lt_of_mul_lt_mul_left (a := b)
  calc
    b * (c * eval p k x) ≤ b * (c * (a * product k (order x))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk.1)
    _ = b * c * a * product k (order x) := by simp only [Nat.mul_assoc]
    _ < product k (order y) := hs
    _ ≤ b * eval p k y := hl.2

def ordinary (m : Monomial) : Factor := make m m []

theorem ordinary_eval (p : NandParameters) (k : ℕ) (m : Monomial) :
    eval p k (ordinary m) = product k m := Nat.mul_one _

theorem ordinary_accurate (p : NandParameters) {m : Monomial} (h : Ordered m) :
    Accurate p (ordinary m) :=
  ⟨h, 1, Nat.one_pos, Eventually.of_forall fun k => by
    rw [ordinary_eval, one_mul, one_mul]; exact ⟨le_rfl, le_rfl⟩⟩

private def rateOrder (r : Rate) : Monomial :=
  (if r.d = 0 then [] else [toLex (.index, r.d)]) ++
  (if r.e = 0 then [] else [toLex (.log, r.e)])

private theorem rateOrdered (r : Rate) : Ordered (rateOrder r) := by
  have h : Axis.log < Axis.index := by decide
  unfold rateOrder
  split_ifs <;> simp_all [Ordered, Good, Nat.pos_of_ne_zero]

private theorem rateTheta (r : Rate) :
    IsTheta (fun k => product k (rateOrder r)) r := by
  have hl : IsTheta Size.logK.evalK ⟨0,1⟩ :=
    (IsTheta.kappa.add (IsTheta.const (show 0 < 2 by decide))).clog (by decide)
  have ht := (IsTheta.kappa.pow r.d).mul (hl.pow r.e)
  have he : r.d • (⟨1,0⟩ : Rate) + r.e • (⟨0,1⟩ : Rate) = r := by
    rcases r with ⟨d,e⟩
    change Rate.mk (d * 1 + e * 0) (d * 0 + e * 1) = _
    simp
  rw [he] at ht
  apply ht.congr
  intro k
  unfold rateOrder
  split_ifs <;> simp_all only [List.nil_append, List.cons_append, product, Sparse.prod,
    ofLex_toLex, Axis.eval, id_eq, pow_zero, one_mul, mul_one]

def parameter (x : String) (r : Rate) : Factor :=
  make (rateOrder r) [] [toLex (x,1)]

theorem parameter_eval (p : NandParameters) (k : ℕ) (x : String) (r : Rate) :
    eval p k (parameter x r) = p.value k x := by
  change 1 * (p.value k x ^ 1 * 1) = _
  simp

theorem parameter_accurate {x : String} {r : Rate} (h : p.rates.lookup x = some r) :
    Accurate p (parameter x r) := by
  obtain ⟨l, t, eq, _⟩ := List.lookup_eq_some_iff.mp h
  have hm : (x,r) ∈ p.rates := by rw [eq]; simp
  obtain ⟨a, i, ha, hu⟩ := p.sound _ hm
  obtain ⟨b, j, hb, hv⟩ := rateTheta r
  refine ⟨rateOrdered r, a*b, Nat.mul_pos ha hb, ?_⟩
  filter_upwards [eventually_ge_atTop i, eventually_ge_atTop j] with k hi hj
  rw [parameter_eval, show order (parameter x r) = rateOrder r from rfl]
  constructor
  · rw [Nat.mul_assoc]
    exact (hu k hi).1.trans (Nat.mul_le_mul_left _ (hv k hj).2)
  · rw [Nat.mul_comm a, Nat.mul_assoc]
    exact (hv k hj).1.trans (Nat.mul_le_mul_left _ (hu k hi).2)

end Factor

namespace Key

variable (p : NandParameters)
abbrev eval (k : ℕ) : Key → ℕ := Sparse.sum (Factor.eval p k)
abbrev Valid := Good (Factor.Accurate p)

def ofNormal (xs : Normal) : Key :=
  xs.map fun t => toLex (Factor.ordinary (ofLex t).1, (ofLex t).2)

theorem ofNormal_eval (k : ℕ) (xs : Normal) : eval p k (ofNormal xs) = value k xs := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    rw [ofNormal, List.map_cons, value_cons]
    change (ofLex t).2 * Factor.eval p k (Factor.ordinary (ofLex t).1) +
      eval p k (ofNormal ts) = _
    rw [Factor.ordinary_eval, ih]

theorem ofNormal_valid {xs : Normal} (h : Asymptotic.Valid xs) : Valid p (ofNormal xs) := by
  induction xs with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨hm, hc, hb, ht⟩ := h
    refine ⟨Factor.ordinary_accurate p hm, hc, ?_, ih ht⟩
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact Prod.Lex.lt_iff.mpr (.inl (hb v hv))

end Key

end SigabaNeo.Circuit.Asymptotic
