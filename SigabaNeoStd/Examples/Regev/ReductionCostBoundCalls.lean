import SigabaNeoStd.Examples.Regev.ReductionCostBoundBase

/-!
# The cost of the reduction: one call

The exact work of one `call` node of the reduction's own code. The steps of an implementation are
bounded through its `tight` field (`Red.steps_le`) and its declared `cost` expression, never
through the values of its `steps` or `size` fields. The cost expressions enter the proof only
through one requirement per operation, `Red.OpBound op b` (`Red.ob_oConst`, ...): the cost is at
most `K · (1 + b ps) ^ 8` for the budget `b` of the operation. When an implementation changes, only
its `ob_` lemma has to be proved again.

## The requirement on the cost expressions

At every call site of the reduction, a parameter is one of three kinds:

* *bounded*: a constant of the reduction (`C.L`, `C.W`, `C.V`, `C.m`, `C.n`, `C.K`, `C.Q`, `κ`,
  ...) or the loop variable of a table scan (below `C.Q`). All of them are at most `M`, which is
  polynomial in `κ` and linear in the adversary's cost.
* *paid*: the element count `c` and width `w` of a region of an oracle node of the adversary. Each
  is adversary-chosen and can be astronomically large (a short `pow2` expression), but the
  adversary pays the glue `c · w` for the oracle node, so `c · w` is at most `M` whenever the
  handler runs. Neither `c` nor `w` alone is bounded: one of them can be `0`.
* *unpaid*: the shape `c`, `w` of a region of the adversary's input buffers. Nobody pays for it.

| Operation | Parameters (kind) | Budget `b` |
|---|---|---|
| `Const` `Lt` `EqW` `KeyEq` `And` `Or` `AndNot` `Mux` `Inc` `Uniform` `DecodeLR` `TMatVec` `MaskDot` `Unpack` `ParseSample` | all bounded | sum of the parameters |
| `QueryRead` | `c w` paid, `h v` paid (or `0 0`), `L W` bounded | `c·w + h·v + L + W` |
| `PortWrite` | `c w` paid, `L W` bounded | `c·w + L + W` |
| `LenRegion` | `c w` unpaid (setup) or paid (answer), `W` bounded | `W` |
| `FillChunks` | `c w` unpaid, `L W` bounded | `L + W` |

`OpBound op b` asks for a constant `K` with `cost ≤ K · (1 + b ps) ^ 8` for all parameters. So a
cost may be any polynomial of degree at most `8` in its budget. A term that mentions a paid `c` or
`w` must be bounded by a polynomial in the product `c · w` (and bounded parameters). Bare `c`,
bare `w`, `clog2 c` and `clog2 w` are not, because the other factor may be `0`. The cost of
`LenRegion` and `FillChunks` must not depend on `c` or `w` at all, not even through `clog2`.

* `Red.Cs`: one constant above the constants of every operation of the reduction.
* `Red.wk_const`, ...: a call whose budget is at most `6 M` costs at most `Cs * (16 * (M + 1) ^ 8)`.
-/

set_option linter.unusedSimpArgs false

namespace SigabaNeo.Examples.Regev.Red

open SigabaNeo.Graph SigabaNeo.Program

/-! ### The requirement on the cost expressions -/

/-- The cost of the implementation of `op` is at most a polynomial of degree `8` in the budget
`b` of its parameters. -/
def OpBound (op : Op) (b : List ℕ → ℕ) : Prop :=
  ∃ K, ∀ pv : List ℕ, pv.length = op.ir.params.length →
    op.impl.cost.eval 0 (op.ir.env pv) ≤ K * (1 + b pv) ^ 8

/-- The budget of `LenRegion⟨c, w, W⟩`. -/
def bLR : List ℕ → ℕ
  | [_, _, W] => W
  | _ => 0

/-- The budget of `FillChunks⟨c, w, L, W⟩`. -/
def bFC : List ℕ → ℕ
  | [_, _, L, W] => L + W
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
def degB : Size → ℕ
  | .const _ => 0
  | .kappa | .var _ => 1
  | .add a b => max (degB a) (degB b)
  | .mul a b => degB a + degB b
  | .clog2 a => degB a
  | .pow2 _ => 0

/-- A coefficient bound of an expression without `2^·`. -/
def coefB : Size → ℕ
  | .const n => n
  | .kappa | .var _ => 1
  | .add a b => coefB a + coefB b
  | .mul a b => coefB a * coefB b
  | .clog2 a => coefB a
  | .pow2 _ => 0

/-- No `2^·`. -/
def noPow2 : Size → Bool
  | .const _ | .kappa | .var _ => true
  | .add a b | .mul a b => noPow2 a && noPow2 b
  | .clog2 a => noPow2 a
  | .pow2 _ => false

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
  | .pow2 _, h => absurd h (by simp [noPow2])

theorem eval_le_poly_of_deg {κ s d : ℕ} {env : String → ℕ} (hκ : κ ≤ s) (hv : ∀ x, env x ≤ s)
    (e : Size) (hp : noPow2 e = true) (hd : degB e ≤ d) : e.eval κ env ≤ coefB e * (1 + s) ^ d :=
  (eval_le_poly hκ hv e hp).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd))

theorem env_le_sum (ir : IR) (ps : List ℕ) (x : String) : ir.env ps x ≤ ps.sum := by
  unfold IR.env
  generalize ir.params = names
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

/-- **A cost expression of degree at most  meets the requirement with the sum budget.** -/
theorem ob_poly (op : Op) (hp : noPow2 op.impl.cost = true) (hd : degB op.impl.cost ≤ 8) :
    OpBound op List.sum :=
  ⟨coefB op.impl.cost, fun pv _ =>
    eval_le_poly_of_deg (Nat.zero_le _) (env_le_sum op.ir pv) _ hp hd⟩

/-! The requirement for the implementations in use. These lemmas are the only facts read from the
cost expressions. -/

theorem ob_oConst : OpBound oConst List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oLt : OpBound oLt List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oEqW : OpBound oEqW List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oKeyEq : OpBound oKeyEq List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oAnd : OpBound oAnd List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oOr : OpBound oOr List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oAndNot : OpBound oAndNot List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oMux : OpBound oMux List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oInc : OpBound oInc List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oUnif : OpBound oUnif List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oDec : OpBound oDec List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oTMV : OpBound oTMV List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oMD : OpBound oMD List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oUnpack : OpBound oUnpack List.sum := ob_poly _ (by decide) (by decide)
theorem ob_oParse : OpBound oParse List.sum := ob_poly _ (by decide) (by decide)
theorem le_pow8 {x s : ℕ} (h : x ≤ 1 + s) : x ≤ (1 + s) ^ 8 :=
  h.trans (Nat.le_self_pow (by norm_num) _)

theorem mul_le_pow8 {x y s : ℕ} (hx : x ≤ 1 + s) (hy : y ≤ 2 * (1 + s)) :
    x * y ≤ 2 * (1 + s) ^ 8 := by
  have h2 : (1 + s) ^ 2 ≤ (1 + s) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc x * y ≤ (1 + s) * (2 * (1 + s)) := Nat.mul_le_mul hx hy
    _ = 2 * (1 + s) ^ 2 := by ring
    _ ≤ 2 * (1 + s) ^ 8 := Nat.mul_le_mul_left _ h2

theorem ob_oLR : OpBound oLR bLR := by
  refine ⟨1, fun pv hpv => ?_⟩
  match pv, hpv with
  | [c, w, W], _ =>
    show W ≤ 1 * (1 + W) ^ 8
    rw [one_mul]; exact le_pow8 (by omega)
theorem ob_oFC : OpBound oFC bFC := by
  refine ⟨1, fun pv hpv => ?_⟩
  match pv, hpv with
  | [c, w, L, W], _ =>
    show L + W ≤ 1 * (1 + (L + W)) ^ 8
    rw [one_mul]; exact le_pow8 (by omega)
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
    (hl : pv.length = op.ir.params.length) : op.impl.steps pv ≤ Co op h * (1 + b pv) ^ 8 := by
  have h1 := steps_le op pv hl
  have h2 := Classical.choose_spec h pv hl
  have hY : 1 ≤ (1 + b pv) ^ 8 := Nat.one_le_pow _ _ (by omega)
  simp only [Co]
  generalize Ct op = c at h1
  generalize Classical.choose h = K at h2
  generalize op.impl.cost.eval 0 (op.ir.env pv) = x at h1 h2
  generalize (1 + b pv) ^ 8 = Y at h2 hY ⊢
  have h3 : c * (x + 1) ≤ c * (K * Y + Y) := Nat.mul_le_mul_left _ (by omega)
  have e : (c + 1) * (K + 1) * Y = c * (K * Y + Y) + (K + 1) * Y := by ring
  omega

/-- The constant of `op` for budgets at most `6 M` (`1679616 = 6 ^ 8`). -/
@[irreducible] noncomputable def Cd (op : Op) {b : List ℕ → ℕ} (h : OpBound op b) : ℕ := 1679616 * Co op h

/-- The constants of the operations, as opaque atoms. -/
@[irreducible] noncomputable def kConst : ℕ := Cd oConst ob_oConst
@[irreducible] noncomputable def kLt : ℕ := Cd oLt ob_oLt
@[irreducible] noncomputable def kEqW : ℕ := Cd oEqW ob_oEqW
@[irreducible] noncomputable def kKeyEq : ℕ := Cd oKeyEq ob_oKeyEq
@[irreducible] noncomputable def kAnd : ℕ := Cd oAnd ob_oAnd
@[irreducible] noncomputable def kOr : ℕ := Cd oOr ob_oOr
@[irreducible] noncomputable def kAndNot : ℕ := Cd oAndNot ob_oAndNot
@[irreducible] noncomputable def kMux : ℕ := Cd oMux ob_oMux
@[irreducible] noncomputable def kInc : ℕ := Cd oInc ob_oInc
@[irreducible] noncomputable def kUnif : ℕ := Cd oUnif ob_oUnif
@[irreducible] noncomputable def kDec : ℕ := Cd oDec ob_oDec
@[irreducible] noncomputable def kTMV : ℕ := Cd oTMV ob_oTMV
@[irreducible] noncomputable def kMD : ℕ := Cd oMD ob_oMD
@[irreducible] noncomputable def kUnpack : ℕ := Cd oUnpack ob_oUnpack
@[irreducible] noncomputable def kParse : ℕ := Cd oParse ob_oParse
@[irreducible] noncomputable def kLR : ℕ := Cd oLR ob_oLR
@[irreducible] noncomputable def kFC : ℕ := Cd oFC ob_oFC
@[irreducible] noncomputable def kQR : ℕ := Cd oQR ob_oQR
@[irreducible] noncomputable def kPW : ℕ := Cd oPW ob_oPW

theorem exists_Cs : ∃ c : ℕ, 1 ≤ c ∧ kConst + 1 ≤ c ∧ kLt + 1 ≤ c ∧ kEqW + 1 ≤ c ∧ kKeyEq + 1 ≤ c ∧ kAnd + 1 ≤ c ∧ kOr + 1 ≤ c ∧ kAndNot + 1 ≤ c ∧ kMux + 1 ≤ c ∧ kInc + 1 ≤ c ∧ kUnif + 1 ≤ c ∧ kDec + 1 ≤ c ∧ kTMV + 1 ≤ c ∧ kMD + 1 ≤ c ∧ kUnpack + 1 ≤ c ∧ kParse + 1 ≤ c ∧ kLR + 1 ≤ c ∧ kFC + 1 ≤ c ∧ kQR + 1 ≤ c ∧ kPW + 1 ≤ c := by
  refine ⟨kConst + kLt + kEqW + kKeyEq + kAnd + kOr + kAndNot + kMux + kInc + kUnif + kDec + kTMV + kMD + kUnpack + kParse + kLR + kFC + kQR + kPW + 1, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- A constant above `Cd op + 1` for every operation. It is chosen, never unfolded: unfolding the
constants of the operations is expensive. -/
noncomputable def Cs : ℕ := Classical.choose exists_Cs

theorem one_le_Cs : 1 ≤ Cs := (Classical.choose_spec exists_Cs).1

theorem hc_Const : Cd oConst ob_oConst + 1 ≤ Cs := by
  rw [show Cd oConst ob_oConst = kConst by unfold kConst; rfl]
  exact (Classical.choose_spec exists_Cs).2.1
theorem hc_Lt : Cd oLt ob_oLt + 1 ≤ Cs := by
  rw [show Cd oLt ob_oLt = kLt by unfold kLt; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.1
theorem hc_EqW : Cd oEqW ob_oEqW + 1 ≤ Cs := by
  rw [show Cd oEqW ob_oEqW = kEqW by unfold kEqW; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.1
theorem hc_KeyEq : Cd oKeyEq ob_oKeyEq + 1 ≤ Cs := by
  rw [show Cd oKeyEq ob_oKeyEq = kKeyEq by unfold kKeyEq; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.1
theorem hc_And : Cd oAnd ob_oAnd + 1 ≤ Cs := by
  rw [show Cd oAnd ob_oAnd = kAnd by unfold kAnd; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.1
theorem hc_Or : Cd oOr ob_oOr + 1 ≤ Cs := by
  rw [show Cd oOr ob_oOr = kOr by unfold kOr; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.1
theorem hc_AndNot : Cd oAndNot ob_oAndNot + 1 ≤ Cs := by
  rw [show Cd oAndNot ob_oAndNot = kAndNot by unfold kAndNot; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.1
theorem hc_Mux : Cd oMux ob_oMux + 1 ≤ Cs := by
  rw [show Cd oMux ob_oMux = kMux by unfold kMux; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.1
theorem hc_Inc : Cd oInc ob_oInc + 1 ≤ Cs := by
  rw [show Cd oInc ob_oInc = kInc by unfold kInc; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.1
theorem hc_Unif : Cd oUnif ob_oUnif + 1 ≤ Cs := by
  rw [show Cd oUnif ob_oUnif = kUnif by unfold kUnif; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.1
theorem hc_Dec : Cd oDec ob_oDec + 1 ≤ Cs := by
  rw [show Cd oDec ob_oDec = kDec by unfold kDec; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.2.1
theorem hc_TMV : Cd oTMV ob_oTMV + 1 ≤ Cs := by
  rw [show Cd oTMV ob_oTMV = kTMV by unfold kTMV; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hc_MD : Cd oMD ob_oMD + 1 ≤ Cs := by
  rw [show Cd oMD ob_oMD = kMD by unfold kMD; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hc_Unpack : Cd oUnpack ob_oUnpack + 1 ≤ Cs := by
  rw [show Cd oUnpack ob_oUnpack = kUnpack by unfold kUnpack; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hc_Parse : Cd oParse ob_oParse + 1 ≤ Cs := by
  rw [show Cd oParse ob_oParse = kParse by unfold kParse; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hc_LR : Cd oLR ob_oLR + 1 ≤ Cs := by
  rw [show Cd oLR ob_oLR = kLR by unfold kLR; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hc_FC : Cd oFC ob_oFC + 1 ≤ Cs := by
  rw [show Cd oFC ob_oFC = kFC by unfold kFC; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hc_QR : Cd oQR ob_oQR + 1 ≤ Cs := by
  rw [show Cd oQR ob_oQR = kQR by unfold kQR; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hc_PW : Cd oPW ob_oPW + 1 ≤ Cs := by
  rw [show Cd oPW ob_oPW = kPW by unfold kPW; rfl]
  exact (Classical.choose_spec exists_Cs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-! ### Calls -/

theorem callGlue_eval (impl : Implementation) (κ : ℕ) (env : String → ℕ) (op : Op)
    (ps : List Size) :
    ((raw impl).callGlue op ps).eval κ env =
      ((op.ir.inputs ++ op.ir.outputs).map fun p =>
        (p.count.subst (substOf (op.ir.params.zip ps))).eval κ env *
        (p.width.subst (substOf (op.ir.params.zip ps))).eval κ env).sum := by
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

theorem fin_bound {c s g X Y : ℕ} (hc : c + 1 ≤ Cs) (hs : s ≤ c * X) (hX : X ≤ 16 * Y)
    (hg : g + 1 ≤ 16 * Y) : s + g + 1 ≤ Cs * (16 * Y) := by
  have e1 : c * X ≤ c * (16 * Y) := Nat.mul_le_mul_left _ hX
  have e2 : (c + 1) * (16 * Y) ≤ Cs * (16 * Y) := Nat.mul_le_mul_right _ hc
  rw [Nat.add_mul, one_mul] at e2
  omega

/-- A call whose budget is at most `6 M` and whose glue is small costs at most
`Cs * (16 * (M + 1) ^ 8)`. -/
theorem wk_op (impl : Implementation) (κ : ℕ) (env : String → ℕ) (ins outs : List Ref) (M : ℕ)
    (op : Op) {b : List ℕ → ℕ} (h : OpBound op b) (ps : List Size)
    (hl : (ps.map (·.eval κ env)).length = op.ir.params.length)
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

section Small

variable (impl : Implementation) (κ : ℕ) (env : String → ℕ) (ins outs : List Ref) (M : ℕ)

theorem wk_const (p1 p2 : Size) (h1 : p1.eval κ env ≤ M) (h2 : p2.eval κ env ≤ M) :
    exactWork impl κ (.call oConst [p1, p2] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oConst ob_oConst [p1, p2] rfl (by simp; omega) ?_ hc_Const
  rw [callGlue_eval]; simp [oConst, Const, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 h1; have := cY M; omega

theorem wk_lt (p1 : Size) (h1 : p1.eval κ env ≤ M) :
    exactWork impl κ (.call oLt [p1] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oLt ob_oLt [p1] rfl (by simp; omega) ?_ hc_Lt
  rw [callGlue_eval]; simp [oLt, Lt, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 h1; have := cY M; omega

theorem wk_eqw (p1 : Size) (h1 : p1.eval κ env ≤ M) :
    exactWork impl κ (.call oEqW [p1] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oEqW ob_oEqW [p1] rfl (by simp; omega) ?_ hc_EqW
  rw [callGlue_eval]; simp [oEqW, EqW, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 h1; have := cY M; omega

theorem wk_keyeq (p1 p2 : Size) (h1 : p1.eval κ env ≤ M) (h2 : p2.eval κ env ≤ M) :
    exactWork impl κ (.call oKeyEq [p1, p2] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oKeyEq ob_oKeyEq [p1, p2] rfl (by simp; omega) ?_ hc_KeyEq
  rw [callGlue_eval]; simp [oKeyEq, KeyEq, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 h1; have := c1 h2; have := cY M; omega

theorem wk_and :
    exactWork impl κ (.call oAnd [] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oAnd ob_oAnd [] rfl (by simp) ?_ hc_And
  rw [callGlue_eval]; simp [oAnd, And, pt, substOf, List.lookup, Size.subst, Size.eval]; have := cY M; omega

theorem wk_or :
    exactWork impl κ (.call oOr [] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oOr ob_oOr [] rfl (by simp) ?_ hc_Or
  rw [callGlue_eval]; simp [oOr, Or, pt, substOf, List.lookup, Size.subst, Size.eval]; have := cY M; omega

theorem wk_andnot :
    exactWork impl κ (.call oAndNot [] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oAndNot ob_oAndNot [] rfl (by simp) ?_ hc_AndNot
  rw [callGlue_eval]; simp [oAndNot, AndNot, pt, substOf, List.lookup, Size.subst, Size.eval]; have := cY M; omega

theorem wk_mux (p1 p2 : Size) (h1 : p1.eval κ env ≤ M) (h2 : p2.eval κ env ≤ M) :
    exactWork impl κ (.call oMux [p1, p2] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oMux ob_oMux [p1, p2] rfl (by simp; omega) ?_ hc_Mux
  rw [callGlue_eval]; simp [oMux, Mux, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c2 h1 h2; have := cY M; omega

theorem wk_inc (p1 : Size) (h1 : p1.eval κ env ≤ M) :
    exactWork impl κ (.call oInc [p1] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oInc ob_oInc [p1] rfl (by simp; omega) ?_ hc_Inc
  rw [callGlue_eval]; simp [oInc, Inc, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 h1; have := cY M; omega

theorem wk_unif (p1 p2 : Size) (h1 : p1.eval κ env ≤ M) (h2 : p2.eval κ env ≤ M) :
    exactWork impl κ (.call oUnif [p1, p2] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oUnif ob_oUnif [p1, p2] rfl (by simp; omega) ?_ hc_Unif
  rw [callGlue_eval]; simp [oUnif, Uniform, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c2 h1 h2; have := cY M; omega

theorem wk_dec (p1 p2 : Size) (h1 : p1.eval κ env ≤ M) (h2 : p2.eval κ env ≤ M) :
    exactWork impl κ (.call oDec [p1, p2] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oDec ob_oDec [p1, p2] rfl (by simp; omega) ?_ hc_Dec
  rw [callGlue_eval]; simp [oDec, DecodeLR, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 h1; have := c1 h2; have := cY M; omega

theorem wk_tmv (p1 p2 p3 : Size) (h1 : p1.eval κ env ≤ M) (h2 : p2.eval κ env ≤ M)
    (h3 : p3.eval κ env ≤ M) :
    exactWork impl κ (.call oTMV [p1, p2, p3] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oTMV ob_oTMV [p1, p2, p3] rfl (by simp; omega) ?_ hc_TMV
  rw [callGlue_eval]; simp [oTMV, TMatVec, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c3 h1 h2 h3; have := c2 h2 h3; have := c1 h1; have := cY M; omega

theorem wk_md (p1 p2 : Size) (h1 : p1.eval κ env ≤ M) (h2 : p2.eval κ env ≤ M) :
    exactWork impl κ (.call oMD [p1, p2] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oMD ob_oMD [p1, p2] rfl (by simp; omega) ?_ hc_MD
  rw [callGlue_eval]; simp [oMD, MaskDot, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c2 h1 h2; have := c1 h1; have := c1 h2; have := cY M; omega

theorem wk_unpack (p1 p2 : Size) (h1 : p1.eval κ env ≤ M) (h2 : p2.eval κ env ≤ M) :
    exactWork impl κ (.call oUnpack [p1, p2] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oUnpack ob_oUnpack [p1, p2] rfl (by simp; omega) ?_
    hc_Unpack
  rw [callGlue_eval]; simp [oUnpack, Unpack, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c2 h1 h2; have := cY M; omega

theorem wk_parse (p1 p2 p3 p4 p5 : Size) (h1 : p1.eval κ env ≤ M) (h2 : p2.eval κ env ≤ M)
    (h3 : p3.eval κ env ≤ M) (h4 : p4.eval κ env ≤ M) (h5 : p5.eval κ env ≤ M) :
    exactWork impl κ (.call oParse [p1, p2, p3, p4, p5] ins outs) env ≤
      Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oParse ob_oParse [p1, p2, p3, p4, p5] rfl (by simp; omega)
    ?_ hc_Parse
  rw [callGlue_eval]; simp [oParse, ParseSample, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c3 h1 h2 h3; have := c2 h1 h3; have := c1 h4; have := c1 h5
  have := cY M; omega

end Small

section Regions

variable (impl : Implementation) (κ : ℕ) (env : String → ℕ) (ins outs : List Ref)

/-- `LenRegion` is charged only for its width argument `W`: its output port has width `0`. -/
theorem wk_lr (c w p3 : Size) (M : ℕ) (h3 : p3.eval κ env ≤ M) :
    exactWork impl κ (.call oLR [c, w, p3] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oLR ob_oLR [c, w, p3] rfl (by simp [bLR]; omega) ?_
    hc_LR
  rw [callGlue_eval]; simp [oLR, LenRegion, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 h3; have := cY M; omega

/-- `FillChunks` is charged only for its arguments `L` and `W`: its output port has width `0`. -/
theorem wk_fc (c w p3 p4 : Size) (M : ℕ) (h3 : p3.eval κ env ≤ M) (h4 : p4.eval κ env ≤ M) :
    exactWork impl κ (.call oFC [c, w, p3, p4] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oFC ob_oFC [c, w, p3, p4] rfl (by simp [bFC]; omega) ?_
    hc_FC
  rw [callGlue_eval]; simp [oFC, FillChunks, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 h3; have := c1 h4; have := cY M; omega

/-- `QueryRead` on regions whose bits are at most `M`. -/
theorem wk_qr (c w h v pL pW : Size) (M : ℕ)
    (hg : c.eval κ env * w.eval κ env + h.eval κ env * v.eval κ env ≤ M)
    (hL : pL.eval κ env ≤ M) (hW : pW.eval κ env ≤ M) :
    exactWork impl κ (.call oQR [c, w, h, v, pL, pW] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oQR ob_oQR [c, w, h, v, pL, pW] rfl
    (by simp [bQR]; omega) ?_ hc_QR
  rw [callGlue_eval]; simp [oQR, QueryRead, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 (le_refl M); have := cY M; omega

/-- `PortWrite` on a region whose bits are at most `M`. -/
theorem wk_pw (c w pL pW : Size) (M : ℕ) (hg : c.eval κ env * w.eval κ env ≤ M)
    (hL : pL.eval κ env ≤ M) (hW : pW.eval κ env ≤ M) :
    exactWork impl κ (.call oPW [c, w, pL, pW] ins outs) env ≤ Cs * (16 * (M + 1) ^ 8) := by
  refine wk_op impl κ env ins outs M oPW ob_oPW [c, w, pL, pW] rfl (by simp [bPW]; omega) ?_
    hc_PW
  rw [callGlue_eval]; simp [oPW, PortWrite, pt, substOf, List.lookup, Size.subst, Size.eval]; have := c1 (le_refl M); have := cY M; omega

end Regions

end SigabaNeo.Examples.Regev.Red
