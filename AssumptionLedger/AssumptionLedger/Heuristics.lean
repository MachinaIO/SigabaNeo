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

/-- Primal/dual BKZ cost `(2 · svpExp) · dim · log₂ q / log₂²(q/σ)` under GSA and lattice sieving
with SVP exponent `svpExp` (`0.292` classical, `0.265` quantum). Applies when:
1. `q / σ ≥ 2^{5/2}` (`logRatio` is non-degenerate above Gaussian heuristic wrap-around);
2. available scalar samples strictly exceed `max(dim, dim · log₂ q / log₂(q/σ))` so optimal BKZ
   sublattice selection has enough equations;
3. the BKZ exponent `(d, e)` is super-polynomial (`0 < d ∨ (d = 0 ∧ 1 < e)`) and strictly dominates
   the `encodeSample` input-scanning exponent `(logSamples.d, logSamples.e)`. -/
def bkzSieveCost (twoSvpExp : ℚ) (hpos : 0 < twoSvpExp) (p : LatticeProfile) : Option Growth :=
  let d := p.dim.d + p.logq.d - 2 * p.logRatio.d
  let e := p.dim.e + p.logq.e - 2 * p.logRatio.e
  let reqSampleDeg : ℚ := max p.dim.d (p.dim.d + p.logq.d - p.logRatio.d)
  let okRatio : Bool :=
    decide (0 < p.logRatio.d ∨
      (p.logRatio.d = 0 ∧ (0 < p.logRatio.e ∨ 5 / 2 ≤ p.logRatio.lo)))
  let okSamples : Bool :=
    decide (0 < p.logSamples.d ∨
      (p.logSamples.d = 0 ∧ (1 < p.logSamples.e ∨
        (p.logSamples.e = 1 ∧ reqSampleDeg < p.logSamples.lo))))
  let okInput : Bool :=
    decide (p.logSamples.d < d ∨ (p.logSamples.d = d ∧ p.logSamples.e < e))
  if okRatio && okSamples && okInput then
    if h : 0 < d ∨ d = 0 ∧ 1 < e then
      some {
        c := twoSvpExp * p.dim.lo * p.logq.lo / p.logRatio.hi ^ 2
        d := d
        e := e
        c_pos := by
          have := p.dim.lo_pos
          have := p.logq.lo_pos
          have := p.logRatio.hi_pos
          positivity
        growing := Or.imp id (fun ⟨hd, he⟩ => ⟨hd, by linarith⟩) h
      }
    else
      none
  else
    none

/-- Classical BKZ + GSA + BDGL16 sieving (`2 · 0.292 = 0.584`). -/
def bkzClassicalCost (p : LatticeProfile) : Option Growth :=
  bkzSieveCost (584 / 1000) (by norm_num) p

/-- Quantum BKZ + GSA + quantum sieving (`2 · 0.265 = 0.53`). -/
def bkzQuantumCost (p : LatticeProfile) : Option Growth :=
  bkzSieveCost (53 / 100) (by norm_num) p

/-- Quantum BKZ is strictly cheaper than classical BKZ whenever BKZ applies. -/
theorem bkzQuantumCost_lt_classical (p : LatticeProfile) {tq tc : Growth}
    (hq : bkzQuantumCost p = some tq) (hc : bkzClassicalCost p = some tc) :
    tq < tc := by
  unfold bkzQuantumCost bkzSieveCost at hq
  unfold bkzClassicalCost bkzSieveCost at hc
  dsimp only at hq hc
  split_ifs at hq hc with hdom h
  injection hq with hq'
  injection hc with hc'
  subst hq' hc'
  rw [growth_lt_iff_lex]
  refine Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩
  dsimp only
  have h1 := p.dim.lo_pos
  have h2 := p.logq.lo_pos
  have h3 := p.logRatio.hi_pos
  have hnum : (53 / 100 : ℚ) * p.dim.lo * p.logq.lo < (584 / 1000 : ℚ) * p.dim.lo * p.logq.lo := by
    nlinarith
  exact div_lt_div_of_pos_right hnum (by positivity)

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
    some (max gAlg gIn)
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
    some (max gTable gIn)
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
