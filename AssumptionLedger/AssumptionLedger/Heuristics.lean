import AssumptionLedger.Core

/-!
# Approved heuristic catalog and asymptotic lattice cost formulas

Human-reviewed heuristic assumptions for `AssumptionLedger`. An attack entry in the ledger may only
depend on propositions listed in `approvedHeuristics` (`ApprovedOnly approvedHeuristics heuristics`
is checked by `decide`), and must supply a kernel-checked conditional proof of `Broken` from
`HeuristicsHold approvedHeuristics heuristics`.

Because `Program.cost` charges `Program.inputBits` and `Cslib.Crypto.ModuleLWE.encodeSample (A, b)`
serializes the full matrix `A` (`2^{logSamples}` rows) before `b`, every sample-reading attack
formula also ensures that its asymptotic budget covers the encoded sample length as well as the
parameter domain where the underlying reduction applies:
1. `lattice.bkz_classical_sieve` — BKZ under the Geometric Series Assumption (GSA) with classical
   BDGL16 sieving (`2^{0.292 β}`, leading constant `0.584 · dim · log₂ q / log₂²(q/σ)`) in the
   super-polynomial block-size regime where scalar samples cover optimal sublattice dimension and
   the BKZ cost dominates sample input scanning.
2. `lattice.bkz_quantum_sieve` — BKZ under GSA with quantum sieving (`2^{0.265 β}`, leading
   constant `0.53 · dim · log₂ q / log₂²(q/σ)`).
3. `lattice.arora_ge` — Arora–Ge algebraic linearization in the bounded-error (`CBD(η)`),
   non-vanishing (`log₂ q` asymptotically exceeding `log₂((2η + 1)^{4η + 2})`, ruling out composite
   moduli `q | (2η + 1)!`), sample-rich regime where `log₂(samples)` strictly covers
   `(2η + 1) · log₂(dim + 2η + 1)`, charging both mod-`q` linear algebra and sample input length.
4. `lattice.bkw` — Blum–Kalai–Wasserman combinatorial collision reduction in the constant-modulus
   (`q ≥ 4`, `q/σ ≥ 2^{5/2}`), sub-exponential sample regime (`2^{Θ(dim / log₂ κ)}`).
-/

namespace AssumptionLedger

open SigabaNeo SigabaNeo.Lattices SigabaNeo.Lattices.Schedules

/-! ### Schedule embeddings into `ModuleLWESchedule` -/

/-- Plain LWE schedule viewed as a rank-`n`, ring-degree-`1` (`2^0`) Module-LWE schedule. -/
def _root_.SigabaNeo.Lattices.Schedules.LWESchedule.toModuleSchedule
    (θ : LWESchedule) : ModuleLWESchedule where
  logN _ := 0
  rank := θ.n
  rank_pos := θ.n_pos
  m := θ.m
  samples_ge κ := by simpa using θ.m_ge κ
  q := θ.q
  q_ge := θ.q_ge
  η := θ.η
  η_pos := θ.η_pos
  secretMode := θ.secretMode
  profile := θ.profile
  fits := by simpa using θ.fits

@[simp] theorem LWESchedule.toModuleSchedule_params (θ : LWESchedule) (κ : ℕ) :
    θ.toModuleSchedule.params κ = (θ.params κ).toModule := rfl

@[simp] theorem LWESchedule.toModuleSchedule_profile (θ : LWESchedule) :
    θ.toModuleSchedule.profile = θ.profile := rfl

/-- Ring-LWE schedule viewed as a rank-`1` Module-LWE schedule. -/
def _root_.SigabaNeo.Lattices.Schedules.RingLWESchedule.toModuleSchedule
    (θ : RingLWESchedule) : ModuleLWESchedule where
  logN := θ.logN
  rank _ := 1
  rank_pos _ := le_rfl
  m := θ.m
  samples_ge κ := by
    have hm := θ.m_pos κ
    have hN : 2 ≤ 2 ^ θ.logN κ := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ θ.logN κ := Nat.pow_le_pow_right (by decide) (θ.logN_pos κ)
    nlinarith
  q := θ.q
  q_ge := θ.q_ge
  η := θ.η
  η_pos := θ.η_pos
  secretMode := θ.secretMode
  profile := θ.profile
  fits := by simpa using θ.fits

@[simp] theorem RingLWESchedule.toModuleSchedule_params (θ : RingLWESchedule) (κ : ℕ) :
    θ.toModuleSchedule.params κ = (θ.params κ).toModule := rfl

@[simp] theorem RingLWESchedule.toModuleSchedule_profile (θ : RingLWESchedule) :
    θ.toModuleSchedule.profile = θ.profile := rfl

/-! ### Asymptotic cost formulas on `LatticeProfile` -/

/-- Exponent-first maximum of two `Growth` bounds. Branching on the concrete rational exponents
`(d, e)` before comparing `.c` keeps `(growthMax g₁ g₂).d` and `(growthMax g₁ g₂).e` definitionally
concrete in WHNF even when `.c` contains symbolic (`opaque`) schedule parameters. -/
def growthMax (g₁ g₂ : Growth) : Growth :=
  if g₁.d < g₂.d ∨ (g₁.d = g₂.d ∧ g₁.e < g₂.e) then
    g₂
  else if g₂.d < g₁.d ∨ (g₂.d = g₁.d ∧ g₂.e < g₁.e) then
    g₁
  else
    { c := max g₁.c g₂.c
      d := g₁.d
      e := g₁.e
      c_pos := lt_of_lt_of_le g₁.c_pos (le_max_left _ _)
      growing := g₁.growing }

theorem growthMax_eq_max (g₁ g₂ : Growth) : growthMax g₁ g₂ = max g₁ g₂ := by
  unfold growthMax
  split_ifs with h12 h21
  · have hlt : g₁ < g₂ :=
      (growth_lt_iff_lex g₁ g₂).mpr (Or.imp id (fun ⟨hd, he⟩ => ⟨hd, Or.inl he⟩) h12)
    exact (max_eq_right hlt.le).symm
  · have hlt : g₂ < g₁ :=
      (growth_lt_iff_lex g₂ g₁).mpr (Or.imp id (fun ⟨hd, he⟩ => ⟨hd, Or.inl he⟩) h21)
    exact (max_eq_left hlt.le).symm
  · have hd : g₁.d = g₂.d := le_antisymm
      (not_lt.mp fun h => h21 (Or.inl h)) (not_lt.mp fun h => h12 (Or.inl h))
    have he : g₁.e = g₂.e := le_antisymm
      (not_lt.mp fun h => h21 (Or.inr ⟨hd.symm, h⟩)) (not_lt.mp fun h => h12 (Or.inr ⟨hd, h⟩))
    rcases le_total g₁.c g₂.c with hle | hge
    · have hg : g₁ ≤ g₂ := by
        rcases lt_or_eq_of_le hle with hlt | hc
        · exact le_of_lt ((growth_lt_iff_lex g₁ g₂).mpr (Or.inr ⟨hd, Or.inr ⟨he, hlt⟩⟩))
        · exact le_of_eq (Growth.ext hc hd he)
      rw [max_eq_right hg]
      exact Growth.ext (max_eq_right hle) hd he
    · have hg : g₂ ≤ g₁ := by
        rcases lt_or_eq_of_le hge with hlt | hc
        · exact le_of_lt ((growth_lt_iff_lex g₂ g₁).mpr
            (Or.inr ⟨hd.symm, Or.inr ⟨he.symm, hlt⟩⟩))
        · exact le_of_eq (Growth.ext hc hd.symm he.symm)
      rw [max_eq_left hg]
      exact Growth.ext (max_eq_left hge) rfl rfl

private theorem dim_d_nonneg (p : LatticeProfile) : 0 ≤ p.dim.d := by
  rcases p.dim_growing with hd | ⟨hd, _⟩
  · exact hd.le
  · exact hd.symm.le

/-- Half-block-size scale `(factor, d, e)` (`β ≤ (2 · factor + o(1)) · κ^d (log₂ κ)^e`) for
primal/dual BKZ under the Gaussian Shortest Vector Heuristic (`log₂ δ(β) ∼ (log₂ β) / (2 β)`):
* **Sublattice BKZ (`0 < logRatio.d ∨ (logRatio.d = 0 ∧ 1 ≤ logRatio.e)`)**: the GSA `log₂ β`
  factor raises the logarithmic exponent from `e₀` to `e₀ + 1` with leading factor `d₀` when
  `0 < d₀` (and `O((log₂ κ)^{e₀} log₂ log₂ κ) = o((log₂ κ)^{e₀ + 1})` when `d₀ = 0 ∧ 0 < e₀`); at
  the logarithmic boundary `logRatio = (0, 1)`, `logFactor / logRatio.lo` is clamped at full-block
  SVP `1 / 2` whenever `d_opt < β`.
* **Sub-logarithmic growing ratio (`logRatio.d = 0 ∧ 0 < logRatio.e < 1`)**: optimal embedding
  dimension clamps at full-block SVP (`d_emb = β`), giving `(dim.d + logq.d, dim.e + logq.e - logRatio.e)`.
* **Constant ratio (`logRatio.d = 0 ∧ logRatio.e = 0 ∧ 5/2 ≤ logRatio.lo`)**: full-block SVP
  (`d_emb = β`) with `(1/2) log₂(2πe) < 41/20`, giving denominator `logRatio.lo - 41/20 > 0`. -/
structure BkzScale where
  factor : ℚ
  d : ℚ
  e : ℚ
  factor_pos : 0 < factor

def bkzBetaScale (p : LatticeProfile) : Option BkzScale :=
  let d0 := p.dim.d + p.logq.d - 2 * p.logRatio.d
  let e0 := p.dim.e + p.logq.e - 2 * p.logRatio.e
  if 0 < p.logRatio.d ∨ (p.logRatio.d = 0 ∧ 1 ≤ p.logRatio.e) then
    if hgrow : 0 < d0 ∨ (d0 = 0 ∧ 0 < e0) then
      let logFactor : ℚ := if 0 < d0 then d0 else e0
      let coeff : ℚ :=
        if p.logRatio.d = 0 ∧ p.logRatio.e = 1 then
          min (logFactor / p.logRatio.lo) (1 / 2)
        else
          logFactor / p.logRatio.lo
      some {
        factor := coeff * p.dim.hi * p.logq.hi / p.logRatio.lo
        d := d0
        e := e0 + 1
        factor_pos := by
          have hlf : 0 < logFactor := by
            dsimp only [logFactor]
            split_ifs with hd
            · exact hd
            · rcases hgrow with h | ⟨_, he⟩
              · exact absurd h hd
              · exact he
          have hrl := p.logRatio.lo_pos
          have hcoeff : 0 < coeff := by
            dsimp only [coeff]
            split_ifs
            · exact lt_min (div_pos hlf hrl) (by norm_num)
            · exact div_pos hlf hrl
          have := p.dim.hi_pos
          have := p.logq.hi_pos
          positivity
      }
    else
      none
  else if p.logRatio.d = 0 ∧ 0 < p.logRatio.e ∧ p.logRatio.e < 1 then
    some {
      factor := (1 / 2) * p.dim.hi * p.logq.hi / p.logRatio.lo
      d := p.dim.d + p.logq.d
      e := p.dim.e + p.logq.e - p.logRatio.e
      factor_pos := by
        have := p.dim.hi_pos
        have := p.logq.hi_pos
        have := p.logRatio.lo_pos
        positivity
    }
  else if hconst : p.logRatio.d = 0 ∧ p.logRatio.e = 0 ∧ 5 / 2 ≤ p.logRatio.lo then
    some {
      factor := (1 / 2) * p.dim.hi * p.logq.hi / (p.logRatio.lo - 41 / 20)
      d := p.dim.d + p.logq.d
      e := p.dim.e + p.logq.e
      factor_pos := by
        have := p.dim.hi_pos
        have := p.logq.hi_pos
        have hden : 0 < p.logRatio.lo - 41 / 20 := by linarith [hconst.2.2]
        positivity
    }
  else
    none

/-- Strict asymptotic domination of a monomial `c · κ^d (log₂ κ)^e` by a direct sample `Band`. -/
def bandCoversMono (b : Band) (c d e : ℚ) : Prop :=
  d < b.d ∨ (d = b.d ∧ (e < b.e ∨ (e = b.e ∧ c < b.lo)))

instance (b : Band) (c d e : ℚ) : Decidable (bandCoversMono b c d e) := by
  unfold bandCoversMono; infer_instance

/-- Whether the schedule supplies enough scalar samples for optimal primal/dual BKZ sublattice
selection (either via `logSamples` strictly above `reqSampleDeg · log₂ κ`, or via a direct
polynomial/quasi-linear `samples` band strictly covering `4 · dim` and the optimal embedding
dimension `d_emb`). -/
def bkzSamplesOk (p : LatticeProfile) : Prop :=
  let reqSampleDeg : ℚ := max p.dim.d (p.dim.d + p.logq.d - p.logRatio.d)
  (0 < p.logSamples.d ∨
    (p.logSamples.d = 0 ∧ (1 < p.logSamples.e ∨
      (p.logSamples.e = 1 ∧ reqSampleDeg < p.logSamples.lo)))) ∨
  ((0 < p.logSamples.d ∨ (p.logSamples.d = 0 ∧ 0 < p.logSamples.e)) ∧
    match p.samples with
    | none => False
    | some b =>
      bandCoversMono b (4 * p.dim.hi) p.dim.d p.dim.e ∧
      if 0 < p.logRatio.d ∨ (p.logRatio.d = 0 ∧ 0 < p.logRatio.e) then
        bandCoversMono b (4 * p.dim.hi * p.logq.hi / p.logRatio.lo)
          (p.dim.d + p.logq.d - p.logRatio.d) (p.dim.e + p.logq.e - p.logRatio.e)
      else
        bandCoversMono b (2 * p.dim.hi * p.logq.hi / (p.logRatio.lo - 41 / 20))
          (p.dim.d + p.logq.d) (p.dim.e + p.logq.e))

instance (p : LatticeProfile) : Decidable (bkzSamplesOk p) := by
  unfold bkzSamplesOk
  cases p.samples <;> dsimp only <;> infer_instance

/-- Primal/dual BKZ–LLL cost under GSA (`log₂ δ(β) ∼ (log₂ β) / (2 β)`) and lattice sieving with
`twoSvpExp = 2 · svpExp` (`0.584` classical, `0.53` quantum). Applies when:
1. `0 ≤ logq.d` and `q / σ ≥ 2^{5/2}` (`logRatio` is non-degenerate above Gaussian heuristic
   wrap-around);
2. available scalar samples (`bkzSamplesOk`) cover optimal sublattice selection;
3. total cost is `growthMax gRed gIn`, combining lattice reduction work `gRed` (super-polynomial
   sieving when `(s.d, s.e) > (0, 1)`, polynomial BKZ tour + SVP work when `(s.d, s.e) = (0, 1)`,
   or multi-tape TM LLL / constant-block BKZ basis reduction `O(D^6 B^3)` at `(0, 1)` in the
   overstretched modulus regime `d₀ < 0 ∨ (d₀ = 0 ∧ e₀ ≤ 0)`) with `encodeSample` input scanning
   `gIn`. -/
def bkzSieveCost (twoSvpExp : ℚ) (hpos : 0 < twoSvpExp) (p : LatticeProfile) : Option Growth :=
  let reqSampleDeg : ℚ := max p.dim.d (p.dim.d + p.logq.d - p.logRatio.d)
  if hdom :
      0 ≤ p.logq.d ∧ (0 < p.logq.d ∨ 0 ≤ p.logq.e) ∧
      (0 < p.logRatio.d ∨
        (p.logRatio.d = 0 ∧ (0 < p.logRatio.e ∨ (p.logRatio.e = 0 ∧ 5 / 2 ≤ p.logRatio.lo)))) ∧
      bkzSamplesOk p then
    have hdim : 0 ≤ p.dim.d := dim_d_nonneg p
    have hlogq : 0 ≤ p.logq.d := hdom.1
    have hsamp : bkzSamplesOk p := hdom.2.2.2
    have hreq : 0 ≤ reqSampleDeg := le_trans hdim (le_max_left _ _)
    let lllC : ℚ := 6 * reqSampleDeg + 3 * p.logq.d + 1
    have hlllPos : 0 < lllC := by dsimp [lllC]; linarith
    let gLll : Growth := {
      c := lllC
      d := 0
      e := 1
      c_pos := hlllPos
      growing := Or.inr ⟨rfl, by norm_num⟩
    }
    let gRed : Growth :=
      match bkzBetaScale p with
      | none => gLll
      | some s =>
        if h : 0 < s.d ∨ s.d = 0 ∧ 1 < s.e then
          { c := twoSvpExp * s.factor
            d := s.d
            e := s.e
            c_pos := mul_pos hpos s.factor_pos
            growing := Or.imp id (fun ⟨hd, he⟩ => ⟨hd, by linarith⟩) h }
        else if s.d = 0 ∧ s.e = 1 then
          { c := lllC + twoSvpExp * s.factor
            d := 0
            e := 1
            c_pos := add_pos hlllPos (mul_pos hpos s.factor_pos)
            growing := Or.inr ⟨rfl, by norm_num⟩ }
        else
          gLll
    let inC : ℚ :=
      if p.logSamples.d = 0 ∧ p.logSamples.e = 1 then
        p.logSamples.hi + p.dim.d + p.logq.d
      else
        p.logSamples.hi
    have hinGrow : 0 < p.logSamples.d ∨ p.logSamples.d = 0 ∧ 0 < p.logSamples.e := by
      rcases hsamp with (hd | ⟨hd, he | ⟨he, _⟩⟩) | ⟨hgrow, _⟩
      · exact Or.inl hd
      · exact Or.inr ⟨hd, by linarith⟩
      · exact Or.inr ⟨hd, by linarith⟩
      · exact hgrow
    let gIn : Growth := {
      c := inC
      d := p.logSamples.d
      e := p.logSamples.e
      c_pos := by
        have := p.logSamples.hi_pos
        dsimp [inC]
        split_ifs <;> linarith
      growing := hinGrow
    }
    some (growthMax gRed gIn)
  else
    none

/-- Classical BKZ + GSA + BDGL16 sieving (`2 · 0.292 = 0.584`). -/
def bkzClassicalCost (p : LatticeProfile) : Option Growth :=
  bkzSieveCost (584 / 1000) (by norm_num) p

/-- Quantum BKZ + GSA + quantum sieving (`2 · 0.265 = 0.53`). -/
def bkzQuantumCost (p : LatticeProfile) : Option Growth :=
  bkzSieveCost (53 / 100) (by norm_num) p

/-- Quantum BKZ never exceeds classical BKZ whenever BKZ applies (strictly cheaper in the
super-polynomial sieve-dominated regime, and equal when LLL or input scanning dominates). -/
theorem bkzQuantumCost_le_classical (p : LatticeProfile) {tq tc : Growth}
    (hq : bkzQuantumCost p = some tq) (hc : bkzClassicalCost p = some tc) :
    tq ≤ tc := by
  unfold bkzQuantumCost bkzSieveCost at hq
  unfold bkzClassicalCost bkzSieveCost at hc
  by_cases hdom :
      0 ≤ p.logq.d ∧ (0 < p.logq.d ∨ 0 ≤ p.logq.e) ∧
      (0 < p.logRatio.d ∨
        (p.logRatio.d = 0 ∧ (0 < p.logRatio.e ∨ (p.logRatio.e = 0 ∧ 5 / 2 ≤ p.logRatio.lo)))) ∧
      bkzSamplesOk p
  · rw [dif_pos hdom] at hq hc
    injection hq with hq'
    injection hc with hc'
    rw [← hq', ← hc', growthMax_eq_max, growthMax_eq_max]
    refine max_le_max ?_ le_rfl
    cases bkzBetaScale p with
    | none => exact le_rfl
    | some s =>
      dsimp only
      split_ifs with h1 h2
      · apply le_of_lt
        rw [growth_lt_iff_lex]
        exact Or.inr ⟨rfl, Or.inr ⟨rfl, mul_lt_mul_of_pos_right (by norm_num) s.factor_pos⟩⟩
      · apply le_of_lt
        rw [growth_lt_iff_lex]
        refine Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩
        dsimp only
        have : (53 / 100 : ℚ) * s.factor < (584 / 1000 : ℚ) * s.factor :=
          mul_lt_mul_of_pos_right (by norm_num) s.factor_pos
        linarith
      · exact le_rfl
  · rw [dif_neg hdom] at hq
    cases hq

/-- Arora–Ge algebraic linearization cost for `CBD(η)` errors. Applies when:
1. `0 < dim.d`, `0 ≤ logq.d`, `(eta.d, eta.e) ≥ (0, 0)`, and `log₂ q` asymptotically exceeds
   `log₂((2η + 1)^{4η + 2})`, ensuring `q` has a prime-power divisor `p^r || q` with
   `p^{r - v_p((2η + 1)!)} > 2η + 1` (preventing `∏_{|z| ≤ η} (x - z)` from vanishing modulo
   composite `q | (2η + 1)!` and recovering exact integer errors `e_i ∈ [-η, η]`);
2. `log₂(samples)` strictly covers `(2 * eta.hi + 1) * max dim.d eta.d * κ^{eta.d} (log₂ κ)^{eta.e + 1}`,
   absorbing polylogarithmic dimension factors and oversampling margin;
3. total cost is the `max` of mod-`q` Howell linear algebra (`O(M^3 · (log₂ q)^4)`) and scanning
   the full `encodeSample (A, b)` bit string (`O(2^{logSamples} · dim · log₂ q)`). -/
def aroraGeCost (p : LatticeProfile) : Option Growth :=
  let reqC : ℚ := (2 * p.eta.hi + 1) * max p.dim.d p.eta.d
  let reqD : ℚ := p.eta.d
  let reqE : ℚ := p.eta.e + 1
  if hdom :
      0 < p.dim.d ∧ 0 ≤ p.logq.d ∧ 0 ≤ p.eta.d ∧ (0 < p.eta.d ∨ 0 ≤ p.eta.e) ∧
      ((p.eta.d = 0 ∧ p.eta.e = 0 ∧
          (0 < p.logq.d ∨ (p.logq.d = 0 ∧ (0 < p.logq.e ∨
            (p.logq.e = 0 ∧ (4 * p.eta.hi + 2) * (2 * p.eta.hi + 1) < p.logq.lo))))) ∨
        (p.eta.d = 0 ∧ 0 < p.eta.e ∧
          (0 < p.logq.d ∨ (p.logq.d = 0 ∧ p.eta.e < p.logq.e))) ∨
        (0 < p.eta.d ∧
          (p.eta.d < p.logq.d ∨ (p.eta.d = p.logq.d ∧
            (p.eta.e + 1 < p.logq.e ∨
              (p.eta.e + 1 = p.logq.e ∧ (4 * p.eta.hi + 2) * p.eta.d < p.logq.lo)))))) ∧
      (reqD < p.logSamples.d ∨
        reqD = p.logSamples.d ∧ (reqE < p.logSamples.e ∨
          reqE = p.logSamples.e ∧ reqC < p.logSamples.lo)) then
    let algC : ℚ := if reqD = 0 ∧ p.eta.e = 0 then 3 * reqC + 4 * p.logq.d else 3 * reqC
    let inC : ℚ :=
      if p.logSamples.d = 0 ∧ p.logSamples.e = 1 then
        p.logSamples.hi + p.dim.d + p.logq.d
      else
        p.logSamples.hi
    have hdim : 0 < p.dim.d := hdom.1
    have hlogq : 0 ≤ p.logq.d := hdom.2.1
    have heta_d : 0 ≤ p.eta.d := hdom.2.2.1
    have heta_e : 0 < p.eta.d ∨ 0 ≤ p.eta.e := hdom.2.2.2.1
    have hsamp : reqD < p.logSamples.d ∨
        reqD = p.logSamples.d ∧ (reqE < p.logSamples.e ∨
          reqE = p.logSamples.e ∧ reqC < p.logSamples.lo) := hdom.2.2.2.2.2
    have hreqC : 0 < reqC := by
      have := p.eta.hi_pos
      have : 0 < max p.dim.d p.eta.d := lt_of_lt_of_le hdim (le_max_left _ _)
      dsimp [reqC]; positivity
    have halgGrow : 0 < reqD ∨ reqD = 0 ∧ 0 < reqE := by
      dsimp [reqD, reqE]
      rcases lt_or_eq_of_le heta_d with hpos | heq
      · exact Or.inl hpos
      · refine Or.inr ⟨heq.symm, ?_⟩
        rcases heta_e with hpos | hge
        · linarith
        · linarith
    have hinGrow : 0 < p.logSamples.d ∨ p.logSamples.d = 0 ∧ 0 < p.logSamples.e := by
      rcases hsamp with hlt | ⟨heqD, hltE | ⟨heqE, _⟩⟩
      · exact Or.inl (lt_of_le_of_lt heta_d hlt)
      · rcases halgGrow with hpos | ⟨hz, hposE⟩
        · exact Or.inl (heqD ▸ hpos)
        · exact Or.inr ⟨heqD.symm.trans hz, lt_trans hposE hltE⟩
      · rcases halgGrow with hpos | ⟨hz, hposE⟩
        · exact Or.inl (heqD ▸ hpos)
        · exact Or.inr ⟨heqD.symm.trans hz, heqE ▸ hposE⟩
    let gAlg : Growth := {
      c := algC
      d := reqD
      e := reqE
      c_pos := by
        dsimp [algC]
        split_ifs <;> positivity
      growing := halgGrow
    }
    let gIn : Growth := {
      c := inC
      d := p.logSamples.d
      e := p.logSamples.e
      c_pos := by
        have := p.logSamples.hi_pos
        dsimp [inC]
        split_ifs <;> positivity
      growing := hinGrow
    }
    some (growthMax gAlg gIn)
  else
    none

/-- Blum–Kalai–Wasserman combinatorial collision attack in the constant-modulus (`q ≥ 4`,
`q / σ ≥ 2^{5/2}`), sub-exponential sample regime (`0 < dim.d`). Using `t = (dim.d / 2) log₂ κ`
stages keeps Fourier bias `exp(-Θ(κ^{dim.d / 2}))` distinguishable in `2^{O(κ^{dim.d / 2})}`
reduced samples while eliminating blocks of width `b = ⌈dim / t⌉` with stage tables of log-size
`(2 · dim.hi · logq.hi / dim.d) · κ^{dim.d} (log₂ κ)^{dim.e - 1}`, returning the `max` of table
reduction work and scanning the full `encodeSample` input. -/
def bkwCost (p : LatticeProfile) : Option Growth :=
  let tableC : ℚ := (2 * p.dim.hi * p.logq.hi) / p.dim.d
  let reqD : ℚ := p.dim.d
  let reqE : ℚ := p.dim.e - 1
  if hdom :
      0 < p.dim.d ∧
      p.logq.d = 0 ∧ p.logq.e = 0 ∧ 2 ≤ p.logq.lo ∧
      p.eta.d = 0 ∧ p.eta.e = 0 ∧
      p.logRatio.d = 0 ∧ p.logRatio.e = 0 ∧ 5 / 2 ≤ p.logRatio.lo ∧
      (reqD < p.logSamples.d ∨
        reqD = p.logSamples.d ∧ (reqE < p.logSamples.e ∨
          reqE = p.logSamples.e ∧ tableC < p.logSamples.lo)) then
    have hdim : 0 < p.dim.d := hdom.1
    have hsamp : reqD < p.logSamples.d ∨
        reqD = p.logSamples.d ∧ (reqE < p.logSamples.e ∨
          reqE = p.logSamples.e ∧ tableC < p.logSamples.lo) :=
      hdom.2.2.2.2.2.2.2.2.2
    have hsampPos : 0 < p.logSamples.d := by
      rcases hsamp with hlt | ⟨heq, _⟩
      · exact lt_trans hdim hlt
      · exact heq ▸ hdim
    let gTable : Growth := {
      c := tableC
      d := reqD
      e := reqE
      c_pos := by
        have := p.dim.hi_pos
        have := p.logq.hi_pos
        dsimp [tableC]; positivity
      growing := Or.inl hdim
    }
    let gIn : Growth := {
      c := p.logSamples.hi
      d := p.logSamples.d
      e := p.logSamples.e
      c_pos := p.logSamples.hi_pos
      growing := Or.inl hsampPos
    }
    some (growthMax gTable gIn)
  else
    none

/-! ### Approved heuristic propositions -/

/-- Proposition that a profile-indexed cost formula `costFn` breaks Module-LWE (decision and
search) and Circular Ring-LWE (decision) on every schedule in its domain. Plain LWE and Ring-LWE
follow automatically through `toModuleSchedule`. -/
def LatticeCostHeuristic (costFn : LatticeProfile → Option Growth) : Prop :=
  (∀ (θ : ModuleLWESchedule) (t : Growth),
    costFn θ.profile = some t → Broken (moduleLWEDecision.problem θ) t) ∧
  (∀ (θ : ModuleLWESchedule) (t : Growth),
    costFn θ.profile = some t → Broken (moduleLWESearch.problem θ) t) ∧
  (∀ (θ : CircularRingLWESchedule) (t : Growth),
    costFn θ.profile = some t → Broken (circularRingLWEDecision.problem θ) t)

def bkzClassicalHeuristic : HeuristicSpec where
  id := "lattice.bkz_classical_sieve"
  title := "BKZ under GSA with classical BDGL16 lattice sieving (2^{0.292 beta})"
  citation := "Becker-Ducas-Gama-Laarhoven 2016 (SODA 2016); Albrecht-Player-Scott 2015"
  statement := LatticeCostHeuristic bkzClassicalCost

def bkzQuantumHeuristic : HeuristicSpec where
  id := "lattice.bkz_quantum_sieve"
  title := "BKZ under GSA with quantum lattice sieving (2^{0.265 beta})"
  citation := "Laarhoven 2015; Albrecht-Player-Scott 2015"
  statement := LatticeCostHeuristic bkzQuantumCost

def aroraGeHeuristic : HeuristicSpec where
  id := "lattice.arora_ge"
  title := "Arora-Ge algebraic linearization on bounded-error LWE"
  citation := "Arora-Ge 2011 (ICALP 2011)"
  statement := LatticeCostHeuristic aroraGeCost

def bkwHeuristic : HeuristicSpec where
  id := "lattice.bkw"
  title := "Blum-Kalai-Wasserman combinatorial reduction in the constant-modulus sample-rich regime"
  citation := "Blum-Kalai-Wasserman 2003 (JACM 2003)"
  statement := LatticeCostHeuristic bkwCost

/-- The human-reviewed catalog of approved heuristics in `AssumptionLedger`. -/
def approvedHeuristics : HeuristicCatalog :=
  [bkzClassicalHeuristic, bkzQuantumHeuristic, aroraGeHeuristic, bkwHeuristic]

/-! ### Conditional reductions for plain LWE and Ring-LWE from `LatticeCostHeuristic` -/

theorem LatticeCostHeuristic.lweDecision {costFn : LatticeProfile → Option Growth}
    (h : LatticeCostHeuristic costFn) (θ : LWESchedule) (t : Growth)
    (hc : costFn θ.profile = some t) :
    Broken (Schedules.lweDecision.problem θ) t :=
  h.1 θ.toModuleSchedule t hc

theorem LatticeCostHeuristic.lweSearch {costFn : LatticeProfile → Option Growth}
    (h : LatticeCostHeuristic costFn) (θ : LWESchedule) (t : Growth)
    (hc : costFn θ.profile = some t) :
    Broken (Schedules.lweSearch.problem θ) t :=
  h.2.1 θ.toModuleSchedule t hc

theorem LatticeCostHeuristic.ringLWEDecision {costFn : LatticeProfile → Option Growth}
    (h : LatticeCostHeuristic costFn) (θ : RingLWESchedule) (t : Growth)
    (hc : costFn θ.profile = some t) :
    Broken (Schedules.ringLWEDecision.problem θ) t :=
  h.1 θ.toModuleSchedule t hc

theorem LatticeCostHeuristic.ringLWESearch {costFn : LatticeProfile → Option Growth}
    (h : LatticeCostHeuristic costFn) (θ : RingLWESchedule) (t : Growth)
    (hc : costFn θ.profile = some t) :
    Broken (Schedules.ringLWESearch.problem θ) t :=
  h.2.1 θ.toModuleSchedule t hc

end AssumptionLedger
