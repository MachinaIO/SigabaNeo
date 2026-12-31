import SigabaNeoStd.Circuit.Ports
import SigabaNeoStd.Circuit.Cost

/-! # Cost bounds for calls on words and regions

For port operations, the budget counts the number of bits in a region. The count and
width need not be bounded separately. Callers supply an upper bound for each machine's
constant so the proofs apply to any collection of operations.
-/

set_option linter.unusedSimpArgs false

namespace SigabaNeo.Circuit.Ports

open SigabaNeo.Circuit.Ops SigabaNeo.Program

/-! ### Steps of implementations -/

/-- The constant of the `tight` field of the implementation of `op`. -/
noncomputable def Ct (op : Op) : ℕ := Classical.choose op.impl.tight

theorem steps_le (op : Op) (pv : List ℕ) (h : pv.length = op.component.params.length) :
    op.impl.steps pv ≤ Ct op * (op.impl.cost.eval 0 (op.component.env pv) + 1) :=
  ((Classical.choose_spec op.impl.tight).2 pv h).1

/-! ### The requirement on the cost expressions -/

/-- The cost of the implementation of `op` is at most a polynomial of degree `8` in the budget
`b` of its parameters. -/
def OpBound (op : Op) (b : List ℕ → ℕ) : Prop :=
  ∃ K, ∀ pv : List ℕ, pv.length = op.component.params.length →
    op.impl.cost.eval 0 (op.component.env pv) ≤ K * (1 + b pv) ^ 8

/-- The budget of `LenRegion⟨c, w, W⟩`. -/
def bLR : List ℕ → ℕ
  | [c, w, W] => c * w + W
  | _ => 0

/-- The budget of `QueryRead⟨c, w, h, v, L, W⟩`. -/
def bQR : List ℕ → ℕ
  | [c, w, h, v, L, W] => c * w + h * v + L + W
  | _ => 0

/-- The budget of `PortWrite⟨c, w, L, W⟩`. -/
def bPW : List ℕ → ℕ
  | [c, w, L, W] => c * w + L + W
  | _ => 0

theorem ob_of {x s : ℕ} (h : x ≤ (1 + s) ^ 3) : x ≤ (1 + s) ^ 8 := by
  have : (1 + s) ^ 3 ≤ (1 + s) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

theorem q1 {a s : ℕ} (ha : a ≤ s) : a ≤ (1 + s) ^ 3 := by
  have : 1 + s ≤ (1 + s) ^ 3 := Nat.le_self_pow (by norm_num) _
  omega

theorem q2 {a b s : ℕ} (ha : a ≤ s) (hb : b ≤ s) : a * b ≤ (1 + s) ^ 3 := by
  calc a * b ≤ (1 + s) * (1 + s) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (1 + s) ^ 3 := by rw [pow_succ, pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)

theorem q3 {a b c s : ℕ} (ha : a ≤ s) (hb : b ≤ s) (hc : c ≤ s) : a * b * c ≤ (1 + s) ^ 3 := by
  calc a * b * c ≤ (1 + s) * (1 + s) * (1 + s) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    _ = (1 + s) ^ 3 := by ring

/-! ### Polynomial cost expressions

A cost expression without `2^·` of degree at most `8`, with `⌈log₂ a⌉` counted as `a`, is at most
a constant times `(1 + s)^8` when every parameter is at most `s` (`ob_poly`). -/

/-- A degree bound of an expression without `2^·`, counting `⌈log₂ a⌉` as `a`. -/
def degB : {idx : Size.Kind} → [Fact (idx = .exact)] → Size idx → ℕ
  | _, _, .const _ => 0
  | _, _, .kappa | _, _, .var _ => 1
  | _, _, .add a b => max (degB a) (degB b)
  | _, _, .mul a b => degB a + degB b
  | _, _, .nthRoot 0 _ => 0
  | _, _, .clog2 a | _, _, .nthRoot _ a => degB a
  | _, _, .pow2 _ => 0
  | _, h, .exponential .. => nomatch h.out

/-- A coefficient bound of an expression without `2^·`. -/
def coefB : {idx : Size.Kind} → [Fact (idx = .exact)] → Size idx → ℕ
  | _, _, .const n => n
  | _, _, .kappa | _, _, .var _ => 1
  | _, _, .add a b => coefB a + coefB b
  | _, _, .mul a b => coefB a * coefB b
  | _, _, .nthRoot 0 _ => 1
  | _, _, .clog2 a | _, _, .nthRoot _ a => coefB a
  | _, _, .pow2 _ => 0
  | _, h, .exponential .. => nomatch h.out

/-- No `2^·`. -/
def noPow2 : {idx : Size.Kind} → [Fact (idx = .exact)] → Size idx → Bool
  | _, _, .const _ | _, _, .kappa | _, _, .var _ => true
  | _, _, .add a b | _, _, .mul a b => noPow2 a && noPow2 b
  | _, _, .clog2 a | _, _, .nthRoot _ a => noPow2 a
  | _, _, .pow2 _ => false
  | _, h, .exponential .. => nomatch h.out

theorem clog_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  (Nat.clog_le_of_le_pow (Nat.lt_size_self n).le).trans (Nat.size_le.mpr Nat.lt_two_pow_self)

/-- With `κ` and every variable at most `s`, the value is at most `coefB · (1 + s)^degB`. -/
theorem eval_le_poly {κ s : ℕ} {env : String → ℕ} (hκ : κ ≤ s) (hv : ∀ x, env x ≤ s) :
    ∀ e : Size, noPow2 e = true → e.eval κ env ≤ coefB e * (1 + s) ^ degB e
  | .const n, _ => by simp [Size.eval, coefB, degB]
  | .kappa, _ => by simp [Size.eval, coefB, degB]; omega
  | .var x, _ => by have := hv x; simp [Size.eval, coefB, degB]; omega
  | .add a b, h => by
    simp only [noPow2, Bool.and_eq_true] at h
    have ha := eval_le_poly hκ hv a h.1
    have hb := eval_le_poly hκ hv b h.2
    have pa : (1 + s) ^ degB a ≤ (1 + s) ^ max (degB a) (degB b) :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have pb : (1 + s) ^ degB b ≤ (1 + s) ^ max (degB a) (degB b) :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    simp only [Size.eval, coefB, degB]
    calc a.eval κ env + b.eval κ env ≤ coefB a * (1 + s) ^ max (degB a) (degB b) +
          coefB b * (1 + s) ^ max (degB a) (degB b) :=
          Nat.add_le_add (ha.trans (Nat.mul_le_mul_left _ pa)) (hb.trans (Nat.mul_le_mul_left _ pb))
      _ = _ := by ring
  | .mul a b, h => by
    simp only [noPow2, Bool.and_eq_true] at h
    have ha := eval_le_poly hκ hv a h.1
    have hb := eval_le_poly hκ hv b h.2
    simp only [Size.eval, coefB, degB]
    calc a.eval κ env * b.eval κ env ≤
          (coefB a * (1 + s) ^ degB a) * (coefB b * (1 + s) ^ degB b) := Nat.mul_le_mul ha hb
      _ = _ := by ring
  | .clog2 a, h => by
    have ha := eval_le_poly hκ hv a h
    simp only [Size.eval, coefB, degB]
    exact (clog_le_self _).trans ha
  | .nthRoot 0 _, _ => by simp [Size.eval, coefB, degB]
  | .nthRoot (q + 1) a, h => by
    have ha := eval_le_poly hκ hv a h
    simp only [Size.eval, coefB, degB]
    exact (Nat.le_self_pow (Nat.succ_ne_zero q) _).trans
      ((Nat.pow_nthRoot_le (.inl (Nat.succ_ne_zero q))).trans ha)
  | .pow2 _, h => absurd h (by simp [noPow2])

theorem eval_le_poly_of_deg {κ s d : ℕ} {env : String → ℕ} (hκ : κ ≤ s) (hv : ∀ x, env x ≤ s)
    (e : Size) (hp : noPow2 e = true) (hd : degB e ≤ d) : e.eval κ env ≤ coefB e * (1 + s) ^ d :=
  (eval_le_poly hκ hv e hp).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd))

theorem env_le_sum (component : Component) (ps : List ℕ) (x : String) : component.env ps x ≤ ps.sum := by
  unfold Component.env
  generalize component.params = names
  induction names generalizing ps with
  | nil => simp
  | cons n ns ih =>
    cases ps with
    | nil => simp
    | cons p ps =>
      simp only [List.zip_cons_cons, List.lookup, List.sum_cons]
      split
      · simp
      · have := ih ps; omega

/-- **A cost expression of degree at most eight meets the requirement with the sum budget.** -/
theorem ob_poly (op : Op) (hp : noPow2 op.impl.cost = true) (hd : degB op.impl.cost ≤ 8) :
    OpBound op List.sum :=
  ⟨coefB op.impl.cost, fun pv _ =>
    eval_le_poly_of_deg (Nat.zero_le _) (env_le_sum op.component pv) _ hp hd⟩

/-! The requirement for the implementations in use. These lemmas are the only facts read from the
cost expressions. -/

theorem ob_oConst : OpBound oConst List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oAndNot : OpBound oAndNot List.sum := ob_poly _ (by decide) (by decide)
theorem le_pow8 {x s : ℕ} (h : x ≤ 1 + s) : x ≤ (1 + s) ^ 8 :=
  h.trans (Nat.le_self_pow (by norm_num) _)

theorem mul_le_pow8 {x y s : ℕ} (hx : x ≤ 1 + s) (hy : y ≤ 2 * (1 + s)) :
    x * y ≤ 2 * (1 + s) ^ 8 := by
  have h2 : (1 + s) ^ 2 ≤ (1 + s) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc x * y ≤ (1 + s) * (2 * (1 + s)) := Nat.mul_le_mul hx hy
    _ = 2 * (1 + s) ^ 2 := by ring
    _ ≤ 2 * (1 + s) ^ 8 := Nat.mul_le_mul_left _ h2

theorem ob_oLR : OpBound oLR bLR := by
  refine ⟨2, fun pv hpv => ?_⟩
  match pv, hpv with
  | [c, w, W], _ =>
    show (c * w + W) * (c * w + W) ≤ 2 * (1 + (c * w + W)) ^ 8
    exact mul_le_pow8 (by omega) (by omega)
theorem ob_oQR : OpBound oQR bQR := by
  refine ⟨2, fun pv hpv => ?_⟩
  match pv, hpv with
  | [c, w, h, v, L, W], _ =>
    show (c * w + h * v + L + W + 1) * (c * w + h * v + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) ≤
      2 * (1 + (c * w + h * v + L + W)) ^ 8
    have := clog_le_self L; have := clog_le_self W
    exact mul_le_pow8 (by omega) (by omega)
theorem ob_oPW : OpBound oPW bPW := by
  refine ⟨2, fun pv hpv => ?_⟩
  match pv, hpv with
  | [c, w, L, W], _ =>
    show (c * w + 1) * (c * w + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) ≤
      2 * (1 + (c * w + L + W)) ^ 8
    have := clog_le_self L; have := clog_le_self W
    exact mul_le_pow8 (by omega) (by omega)

/-! ### Constants -/

/-- The constant of `op` under the requirement `h`. -/
@[irreducible] noncomputable def Co (op : Op) {b : List ℕ → ℕ} (h : OpBound op b) : ℕ :=
  (Ct op + 1) * (Classical.choose h + 1)

theorem steps_le_budget (op : Op) {b : List ℕ → ℕ} (h : OpBound op b) (pv : List ℕ)
    (hl : pv.length = op.component.params.length) : op.impl.steps pv ≤ Co op h * (1 + b pv) ^ 8 := by
  have h1 := steps_le op pv hl
  have h2 := Classical.choose_spec h pv hl
  have hY : 1 ≤ (1 + b pv) ^ 8 := Nat.one_le_pow _ _ (by omega)
  simp only [Co]
  generalize Ct op = c at h1
  generalize Classical.choose h = K at h2
  generalize op.impl.cost.eval 0 (op.component.env pv) = x at h1 h2
  generalize (1 + b pv) ^ 8 = Y at h2 hY ⊢
  have h3 : c * (x + 1) ≤ c * (K * Y + Y) := Nat.mul_le_mul_left _ (by omega)
  have e : (c + 1) * (K + 1) * Y = c * (K * Y + Y) + (K + 1) * Y := by ring
  omega

/-- The constant of `op` for budgets at most `6 M` (`1679616 = 6 ^ 8`). -/
@[irreducible] noncomputable def Cd (op : Op) {b : List ℕ → ℕ} (h : OpBound op b) : ℕ := 1679616 * Co op h

@[irreducible] noncomputable def kConst : ℕ := Cd oConst ob_oConst
@[irreducible] noncomputable def kAndNot : ℕ := Cd oAndNot ob_oAndNot
@[irreducible] noncomputable def kLR : ℕ := Cd oLR ob_oLR
@[irreducible] noncomputable def kQR : ℕ := Cd oQR ob_oQR
@[irreducible] noncomputable def kPW : ℕ := Cd oPW ob_oPW

/-! ### Calls -/

theorem callGlue_eval (impl : Implementation) (κ : ℕ) (env : String → ℕ) (op : Op)
    (ps : List Size) :
    ((raw impl).callGlue op ps).eval κ env =
      ((op.component.inputs ++ op.component.outputs).map fun p =>
        (p.count.subst (substOf (op.component.params.zip ps))).eval κ env *
        (p.width.subst (substOf (op.component.params.zip ps))).eval κ env).sum := by
  simp [Implementation.callGlue, Function.comp_def]

theorem work_call (impl : Implementation) (κ : ℕ) (env : String → ℕ) (op : Op) (ps : List Size)
    (ins outs : List Ref) :
    exactWork impl κ (.call op ps ins outs) env =
      op.impl.steps (ps.map (·.eval κ env)) + ((raw impl).callGlue op ps).eval κ env + 1 := rfl

theorem c1 {a M : ℕ} (ha : a ≤ M) : a ≤ (M + 1) ^ 8 := by
  have : M + 1 ≤ (M + 1) ^ 8 := Nat.le_self_pow (by norm_num) _
  omega

theorem c2 {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) : a * b ≤ (M + 1) ^ 8 := by
  calc a * b ≤ (M + 1) * (M + 1) := Nat.mul_le_mul (by omega) (by omega)
    _ = (M + 1) ^ 2 := by ring
    _ ≤ (M + 1) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem c3 {a b c M : ℕ} (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) : a * b * c ≤ (M + 1) ^ 8 := by
  calc a * b * c ≤ (M + 1) * (M + 1) * (M + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    _ = (M + 1) ^ 3 := by ring
    _ ≤ (M + 1) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem cY (M : ℕ) : 1 ≤ (M + 1) ^ 8 := Nat.one_le_pow 8 (M + 1) (by omega)

theorem fin_bound {Cs c s g X Y : ℕ} (hc : c + 1 ≤ Cs) (hs : s ≤ c * X) (hX : X ≤ 16 * Y)
    (hg : g + 1 ≤ 16 * Y) : s + g + 1 ≤ Cs * (16 * Y) := by
  have e1 : c * X ≤ c * (16 * Y) := Nat.mul_le_mul_left _ hX
  have e2 : (c + 1) * (16 * Y) ≤ Cs * (16 * Y) := Nat.mul_le_mul_right _ hc
  rw [Nat.add_mul, one_mul] at e2
  omega

/-- A call whose budget is at most `6 M` and whose glue is small costs at most
`Cs * (16 * (M + 1) ^ 8)`. -/
theorem wk_op {Cs : ℕ} (impl : Implementation) (κ : ℕ) (env : String → ℕ) (ins outs : List Ref) (M : ℕ)
    (op : Op) {b : List ℕ → ℕ} (h : OpBound op b) (ps : List Size)
    (hl : (ps.map (·.eval κ env)).length = op.component.params.length)
    (hB : b (ps.map (·.eval κ env)) ≤ 6 * M)
    (hG : ((raw impl).callGlue op ps).eval κ env + 1 ≤ 16 * (M + 1) ^ 8)
    (hC : Cd op h + 1 ≤ Cs) :
    exactWork impl κ (.call op ps ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  rw [work_call]
  have hs := steps_le_budget op h _ hl
  have hp : (1 + b (ps.map (·.eval κ env))) ^ 8 ≤ (6 * (M + 1)) ^ 8 :=
    Nat.pow_le_pow_left (by omega) 8
  have e : (6 * (M + 1)) ^ 8 = 1679616 * (M + 1) ^ 8 := by ring
  have hs' : op.impl.steps (ps.map (·.eval κ env)) ≤ Cd op h * (M + 1) ^ 8 := by
    calc _ ≤ Co op h * (1 + b (ps.map (·.eval κ env))) ^ 8 := hs
      _ ≤ Co op h * (1679616 * (M + 1) ^ 8) := Nat.mul_le_mul_left _ (e ▸ hp)
      _ = _ := by simp only [Cd]; ring
  exact fin_bound hC hs' (by omega) hG

theorem wk_const {Cs : ℕ} (hc_Const : Cd oConst ob_oConst + 1 ≤ Cs)
    (impl : Implementation) (κ : ℕ) (env : String → ℕ) (ins outs : List Ref) (M : ℕ)
    (p1 p2 : Size) (h1 : p1.eval κ env ≤ M) (h2 : p2.eval κ env ≤ M) :
    exactWork impl κ (.call oConst [p1, p2] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oConst ob_oConst [p1, p2] rfl (by simp; omega) ?_ hc_Const
  rw [callGlue_eval]; simp [oConst, Const, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 h1; have := cY M; omega

theorem wk_andnot {Cs : ℕ} (hc_AndNot : Cd oAndNot ob_oAndNot + 1 ≤ Cs)
    (impl : Implementation) (κ : ℕ) (env : String → ℕ) (ins outs : List Ref) (M : ℕ) :
    exactWork impl κ (.call oAndNot [] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oAndNot ob_oAndNot [] rfl (by simp) ?_ hc_AndNot
  rw [callGlue_eval]; simp [oAndNot, AndNot, pt, substOf, List.lookup, Size.subst, Size.eval]; have := cY M; omega

/-- `LenRegion` writes up to `M` bits, given the encoded length. -/
theorem wk_lr {Cs : ℕ} (hc_LR : Cd oLR ob_oLR + 1 ≤ Cs)
    (impl : Implementation) (κ : ℕ) (env : String → ℕ) (ins outs : List Ref)
    (c w pW : Size) (M : ℕ) (hg : c.eval κ env * w.eval κ env ≤ M)
    (hW : pW.eval κ env ≤ M) :
    exactWork impl κ (.call oLR [c, w, pW] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oLR ob_oLR [c, w, pW] rfl (by simp [bLR]; omega) ?_
    hc_LR
  rw [callGlue_eval]; simp [oLR, LenRegion, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 (le_refl M); have := cY M; omega

/-- `QueryRead` on regions whose bits are at most `M`. -/
theorem wk_qr {Cs : ℕ} (hc_QR : Cd oQR ob_oQR + 1 ≤ Cs)
    (impl : Implementation) (κ : ℕ) (env : String → ℕ) (ins outs : List Ref)
    (c w h v pL pW : Size) (M : ℕ)
    (hg : c.eval κ env * w.eval κ env + h.eval κ env * v.eval κ env ≤ M)
    (hL : pL.eval κ env ≤ M) (hW : pW.eval κ env ≤ M) :
    exactWork impl κ (.call oQR [c, w, h, v, pL, pW] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oQR ob_oQR [c, w, h, v, pL, pW] rfl
    (by simp [bQR]; omega) ?_ hc_QR
  rw [callGlue_eval]; simp [oQR, QueryRead, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 (le_refl M); have := cY M; omega

/-- `PortWrite` on a region whose bits are at most `M`. -/
theorem wk_pw {Cs : ℕ} (hc_PW : Cd oPW ob_oPW + 1 ≤ Cs)
    (impl : Implementation) (κ : ℕ) (env : String → ℕ) (ins outs : List Ref)
    (c w pL pW : Size) (M : ℕ) (hg : c.eval κ env * w.eval κ env ≤ M)
    (hL : pL.eval κ env ≤ M) (hW : pW.eval κ env ≤ M) :
    exactWork impl κ (.call oPW [c, w, pL, pW] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oPW ob_oPW [c, w, pL, pW] rfl (by simp [bPW]; omega) ?_
    hc_PW
  rw [callGlue_eval]; simp [oPW, PortWrite, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 (le_refl M); have := cY M; omega

end SigabaNeo.Circuit.Ports
