import SigabaNeoStd.Lattices.LWE
import SigabaNeoStd.Lattices.RingLWE
import SigabaNeoStd.Lattices.ModuleLWE
import SigabaNeoStd.Lattices.CircularRingLWE

/-!
# Frozen lattice assumption regimes and problem families

Assumption parameter spaces (`Regime`s) belong to the assumption definitions in `SigabaNeoStd`, not
to individual problems, and carry **no** hard-coded strength (`Hmax`) and **no** artificial sample
cap (`m ≤ N`). Instead:

* each regime maps the security parameter `κ` to concrete parameter sequences (`n`/`logN`/`rank`,
  `m`, `q`, `η`, secret distribution) together with a tight asymptotic `LatticeProfile` of rational
  `Band`s (`lo · κ^d (log₂ κ)^e ≤ f κ ≤ hi · κ^d (log₂ κ)^e` eventually) and a proof `fits` that
  the parameters stay inside those bands;
* sample counts are tracked through `logSamples` (`log₂` of total scalar samples), uniformly
  covering polynomial sample budgets (`m ≤ N`, `m = N^k`) as well as superpolynomial / unbounded
  sample regimes;
* each single-slot lattice `Params` type implements `SigabaNeo.DSL.HasRegime`, so a `sigaba problem`
  can simply list `CircularRingLWE` (allowing any regime), `RingLWE where (·.PolyModulus)`
  (restricting regimes by a predicate), or `RingLWE (regime := r₀)` (fixing a single regime);
* all attack bounds (lattice reduction with classical or quantum sieving, Arora–Ge linearization,
  Coded-BKW, and unconditional secret-search bounds) live in the external `AssumptionLedger`
  package, where current strength is computed as the `min` across all applicable entries.

Once reviewed and recorded in `AssumptionLedger` by canonical value hash
(`SigabaNeoStd.AssumptionHash`), the definitions in this module are immutable; any incompatible
change must be introduced as a new versioned definition.
-/

namespace SigabaNeo.Lattices.Regimes

open SigabaNeo Filter

/-! ### Asymptotic monomials and tight bands -/

/-- An asymptotic monomial `a · κ^d · (log₂ κ)^e` with positive rational coefficient `a`. -/
structure Mono where
  a : ℚ
  d : ℚ
  e : ℚ
  a_pos : 0 < a
  deriving DecidableEq

/-- Value of a monomial at `κ`. -/
noncomputable def Mono.eval (m : Mono) (κ : ℕ) : ℝ :=
  (m.a : ℝ) * (κ : ℝ) ^ (m.d : ℝ) * (Real.logb 2 κ) ^ (m.e : ℝ)

/-- Whether a monomial grows to infinity with `κ`. -/
def Mono.Growing (m : Mono) : Prop :=
  0 < m.d ∨ m.d = 0 ∧ 0 < m.e

instance (m : Mono) : Decidable m.Growing := by
  unfold Mono.Growing; infer_instance

/-- Convert a growing monomial into a `Growth` triple `(a, d, e)`. -/
def Mono.toGrowth (m : Mono) (h : m.Growing) : Growth where
  c := m.a
  d := m.d
  e := m.e
  c_pos := m.a_pos
  growing := h

/-- A tight asymptotic band `[lo, hi] · κ^d · (log₂ κ)^e` with `0 < lo ≤ hi`. Sharing `(d, e)`
between the lower and upper bounds pins the exact asymptotic order of the parameter sequence. -/
structure Band where
  lo : ℚ
  hi : ℚ
  d : ℚ
  e : ℚ
  lo_pos : 0 < lo
  lo_le_hi : lo ≤ hi
  deriving DecidableEq

theorem Band.hi_pos (b : Band) : 0 < b.hi := lt_of_lt_of_le b.lo_pos b.lo_le_hi

def Band.loMono (b : Band) : Mono := ⟨b.lo, b.d, b.e, b.lo_pos⟩

def Band.hiMono (b : Band) : Mono := ⟨b.hi, b.d, b.e, b.hi_pos⟩

/-- Exact constant band `c = lo = hi` at exponents `(d, e)`. -/
def Band.exact (c d e : ℚ) (hc : 0 < c) : Band := ⟨c, c, d, e, hc, le_rfl⟩

/-- Whether the band's asymptotic scale grows with `κ`. -/
def Band.Growing (b : Band) : Prop :=
  0 < b.d ∨ b.d = 0 ∧ 0 < b.e

instance (b : Band) : Decidable b.Growing := by
  unfold Band.Growing; infer_instance

/-- Eventually `f κ` lies between `b.loMono.eval κ` and `b.hiMono.eval κ`. -/
def Band.InBand (b : Band) (f : ℕ → ℝ) : Prop :=
  ∀ᶠ κ in atTop, b.loMono.eval κ ≤ f κ ∧ f κ ≤ b.hiMono.eval κ

/-- Optional asymptotic band membership (`True` when `none`). -/
def Band.InOptBand : Option Band → (ℕ → ℝ) → Prop
  | none, _ => True
  | some b, f => b.InBand f

/-! ### Secret distribution modes and noise width -/

/-- Secret law choice in standard lattice regimes: short `CBD(η)` secrets or uniform mod `q`. -/
inductive SecretMode where
  | cbd
  | uniform
  deriving DecidableEq, Repr

/-- Convert `SecretMode` and noise parameter `η` into `SecretDist`. -/
def SecretMode.toDist : SecretMode → ℕ → SecretDist
  | .cbd, η => .cbd η
  | .uniform, _ => .uniform

/-- Standard deviation `√(η / 2)` of the centered binomial distribution `CBD(η)`. -/
noncomputable def cbdWidth (η : ℕ) : ℝ := Real.sqrt ((η : ℝ) / 2)

/-! ### Unified asymptotic profile of a lattice regime -/

/-- Asymptotic bands for the core quantities governing lattice attacks:
* `dim`: total scalar secret dimension (`n`, `N`, or `rank · N`);
* `logq`: `log₂ q`;
* `eta`: centered-binomial parameter `η`;
* `logRatio`: `log₂(q / √(η / 2))`;
* `logSamples`: `log₂` of the total number of scalar samples (`m`, `m · N`, or `rows · N`);
* `samples`: optional direct polynomial/quasi-linear band for the scalar sample count itself
  (distinguishing e.g. `Θ(n log₂ κ)` leftover-hash samples from under-sampled `m < n` regimes
  that share the same `logSamples.lo`). -/
structure LatticeProfile where
  dim : Band
  logq : Band
  eta : Band
  logRatio : Band
  logSamples : Band
  samples : Option Band := none
  dim_growing : dim.Growing
  deriving DecidableEq

/-- Predicate asserting that concrete sequences `dim`, `q`, `η` and `scalarSamples` eventually
lie in the profile's bands with `σ ≤ q / 2` (`1 ≤ log₂(q / σ)`). -/
def LatticeProfile.Fits (p : LatticeProfile) (dim q η scalarSamples : ℕ → ℕ) : Prop :=
  p.dim.InBand (fun κ => (dim κ : ℝ)) ∧
  p.logq.InBand (fun κ => Real.logb 2 (q κ)) ∧
  p.eta.InBand (fun κ => (η κ : ℝ)) ∧
  p.logRatio.InBand (fun κ => Real.logb 2 ((q κ : ℝ) / cbdWidth (η κ))) ∧
  p.logSamples.InBand (fun κ => Real.logb 2 (scalarSamples κ)) ∧
  (∀ᶠ κ in atTop, 1 ≤ Real.logb 2 ((q κ : ℝ) / cbdWidth (η κ))) ∧
  Band.InOptBand p.samples (fun κ => (scalarSamples κ : ℝ))

/-- The modulus `q κ` grows at most polynomially in `κ` (`log₂ q = O(log₂ κ)`, i.e. `logq.d = 0`
and `logq.e ≤ 1`). -/
def LatticeProfile.PolyModulus (p : LatticeProfile) : Prop :=
  p.logq.d = 0 ∧ p.logq.e ≤ 1

instance (p : LatticeProfile) : Decidable p.PolyModulus := by
  unfold LatticeProfile.PolyModulus; infer_instance

/-- Under `p.Fits dim q η scalarSamples` and `p.PolyModulus`, `q κ` is eventually bounded above by
a polynomial `κ ^ C`. -/
theorem LatticeProfile.Fits.eventually_q_le_pow_of_polyModulus {p : LatticeProfile}
    {dim q η scalarSamples : ℕ → ℕ}
    (hfits : p.Fits dim q η scalarSamples) (hq : ∀ κ, 1 ≤ q κ)
    (hpoly : p.PolyModulus) :
    ∃ C : ℕ, ∀ᶠ κ in atTop, q κ ≤ κ ^ C := by
  refine ⟨Nat.ceil p.logq.hi, ?_⟩
  filter_upwards [hfits.2.1, eventually_ge_atTop 2] with κ hlogq hκ
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast (by omega : 0 < κ)
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (κ : ℝ) := by
    have h2 : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h2
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hlog_pos : (0 : ℝ) < Real.logb 2 (κ : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hrpow : (Real.logb 2 (κ : ℝ)) ^ (p.logq.e : ℝ) ≤ Real.logb 2 (κ : ℝ) := by
    calc (Real.logb 2 (κ : ℝ)) ^ (p.logq.e : ℝ)
        ≤ (Real.logb 2 (κ : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by exact_mod_cast hpoly.2)
      _ = Real.logb 2 (κ : ℝ) := Real.rpow_one _
  have hceil : (p.logq.hi : ℝ) ≤ (Nat.ceil p.logq.hi : ℝ) := by
    exact_mod_cast Nat.le_ceil p.logq.hi
  have hhi : p.logq.hiMono.eval κ ≤ (Nat.ceil p.logq.hi : ℝ) * Real.logb 2 (κ : ℝ) := by
    simp only [Band.hiMono, Mono.eval, hpoly.1, Rat.cast_zero, Real.rpow_zero, mul_one]
    have hhi_nonneg : (0 : ℝ) ≤ (p.logq.hi : ℝ) := by exact_mod_cast p.logq.hi_pos.le
    exact mul_le_mul hceil hrpow (Real.rpow_nonneg hlog_pos.le _) (hhi_nonneg.trans hceil)
  have hpow_log :
      (Nat.ceil p.logq.hi : ℝ) * Real.logb 2 (κ : ℝ) =
        Real.logb 2 (((κ ^ Nat.ceil p.logq.hi : ℕ) : ℝ)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hκ_pos]
  have hq_pos : (0 : ℝ) < (q κ : ℝ) := by exact_mod_cast (hq κ)
  have hpow_pos : (0 : ℝ) < ((κ ^ Nat.ceil p.logq.hi : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ κ (by omega)
  have hlog_le : Real.logb 2 (q κ : ℝ) ≤ Real.logb 2 (((κ ^ Nat.ceil p.logq.hi : ℕ) : ℝ)) :=
    hlogq.2.trans (hhi.trans_eq hpow_log)
  have hreal_le : (q κ : ℝ) ≤ ((κ ^ Nat.ceil p.logq.hi : ℕ) : ℝ) := by
    calc (q κ : ℝ)
        = (2 : ℝ) ^ Real.logb 2 (q κ : ℝ) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hq_pos).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 (((κ ^ Nat.ceil p.logq.hi : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
      _ = ((κ ^ Nat.ceil p.logq.hi : ℕ) : ℝ) :=
          Real.rpow_logb (by norm_num) (by norm_num) hpow_pos
  exact_mod_cast hreal_le

/-! ### Parameter regimes (`Shape`s) -/

/-- Frozen parameter regime for plain LWE (`LWE` and `SearchLWE`). -/
structure LWERegime where
  n : ℕ → ℕ
  n_pos : ∀ κ, 1 ≤ n κ
  m : ℕ → ℕ
  m_ge : ∀ κ, 2 ≤ m κ
  q : ℕ → ℕ
  q_ge : ∀ κ, 2 ≤ q κ
  η : ℕ → ℕ
  η_pos : ∀ κ, 1 ≤ η κ
  secretMode : SecretMode := .cbd
  profile : LatticeProfile
  fits : profile.Fits n q η m

def LWERegime.params (θ : LWERegime) (κ : ℕ) : LWE.Params where
  n := θ.n κ
  m := θ.m κ
  q := θ.q κ
  error := .cbd (θ.η κ)
  secret := θ.secretMode.toDist (θ.η κ)
  q_pos := by have := θ.q_ge κ; omega

/-- Whether `θ`'s modulus `q κ` grows at most polynomially in `κ`. -/
abbrev LWERegime.PolyModulus (θ : LWERegime) : Prop := θ.profile.PolyModulus

noncomputable instance : DecidableEq LWERegime := Classical.decEq _

/-- Frozen parameter regime for Ring-LWE over `ℤ_q[X]/(X^{2^{logN}} + 1)`. No upper cap is placed
on the ring sample count `m`; sample-rich attacks are accounted for in `AssumptionLedger`. -/
structure RingLWERegime where
  logN : ℕ → ℕ
  logN_pos : ∀ κ, 1 ≤ logN κ
  m : ℕ → ℕ
  m_pos : ∀ κ, 1 ≤ m κ
  q : ℕ → ℕ
  q_ge : ∀ κ, 2 ≤ q κ
  η : ℕ → ℕ
  η_pos : ∀ κ, 1 ≤ η κ
  secretMode : SecretMode := .cbd
  profile : LatticeProfile
  fits : profile.Fits (fun κ => 2 ^ logN κ) q η (fun κ => m κ * 2 ^ logN κ)

def RingLWERegime.params (θ : RingLWERegime) (κ : ℕ) : RingLWE.Params where
  N := 2 ^ θ.logN κ
  m := θ.m κ
  q := θ.q κ
  error := .cbd (θ.η κ)
  secret := θ.secretMode.toDist (θ.η κ)
  q_pos := by have := θ.q_ge κ; omega

/-- Whether `θ`'s modulus `q κ` grows at most polynomially in `κ`. -/
abbrev RingLWERegime.PolyModulus (θ : RingLWERegime) : Prop := θ.profile.PolyModulus

noncomputable instance : DecidableEq RingLWERegime := Classical.decEq _

/-- Frozen parameter regime for Module-LWE over `ℤ_q[X]/(X^{2^{logN}} + 1)` of module rank `rank`. -/
structure ModuleLWERegime where
  logN : ℕ → ℕ
  rank : ℕ → ℕ
  rank_pos : ∀ κ, 1 ≤ rank κ
  m : ℕ → ℕ
  samples_ge : ∀ κ, 2 ≤ m κ * 2 ^ logN κ
  q : ℕ → ℕ
  q_ge : ∀ κ, 2 ≤ q κ
  η : ℕ → ℕ
  η_pos : ∀ κ, 1 ≤ η κ
  secretMode : SecretMode := .cbd
  profile : LatticeProfile
  fits : profile.Fits (fun κ => rank κ * 2 ^ logN κ) q η (fun κ => m κ * 2 ^ logN κ)

def ModuleLWERegime.params (θ : ModuleLWERegime) (κ : ℕ) : ModuleLWE.Params where
  N := 2 ^ θ.logN κ
  rank := θ.rank κ
  m := θ.m κ
  q := θ.q κ
  error := .cbd (θ.η κ)
  secret := θ.secretMode.toDist (θ.η κ)
  q_pos := by have := θ.q_ge κ; omega

/-- Whether `θ`'s modulus `q κ` grows at most polynomially in `κ`. -/
abbrev ModuleLWERegime.PolyModulus (θ : ModuleLWERegime) : Prop := θ.profile.PolyModulus

noncomputable instance : DecidableEq ModuleLWERegime := Classical.decEq _

/-- Frozen parameter regime for Circular Ring-LWE with automorphism keys `J` and gadget length
`τ`. Total ring rows `m + τ · |J|` are unconstrained by `2^{logN}`. -/
structure CircularRingLWERegime where
  logN : ℕ → ℕ
  logN_pos : ∀ κ, 1 ≤ logN κ
  m : ℕ → ℕ
  J : ℕ → List ℕ
  τ : ℕ → ℕ
  rows_pos : ∀ κ, 1 ≤ m κ + τ κ * (J κ).length
  q : ℕ → ℕ
  q_ge : ∀ κ, 2 ≤ q κ
  η : ℕ → ℕ
  η_pos : ∀ κ, 1 ≤ η κ
  secretMode : SecretMode := .cbd
  profile : LatticeProfile
  fits : profile.Fits (fun κ => 2 ^ logN κ) q η
    (fun κ => (m κ + τ κ * (J κ).length) * 2 ^ logN κ)

def CircularRingLWERegime.baseParams (θ : CircularRingLWERegime) (κ : ℕ) : RingLWE.Params where
  N := 2 ^ θ.logN κ
  m := θ.m κ
  q := θ.q κ
  error := .cbd (θ.η κ)
  secret := θ.secretMode.toDist (θ.η κ)
  q_pos := by have := θ.q_ge κ; omega

def CircularRingLWERegime.params (θ : CircularRingLWERegime) (κ : ℕ) :
    CircularRingLWE.Params :=
  ⟨θ.baseParams κ, θ.J κ, θ.τ κ⟩

/-- Whether `θ`'s modulus `q κ` grows at most polynomially in `κ`. -/
abbrev CircularRingLWERegime.PolyModulus (θ : CircularRingLWERegime) : Prop :=
  θ.profile.PolyModulus

noncomputable instance : DecidableEq CircularRingLWERegime := Classical.decEq _

/-! ### Strength-free frozen assumption families -/

/-- A frozen assumption definition: its shape type and indexed computational problem, without any
embedded strength bound. -/
structure FrozenFamily where
  Shape : Type
  problem : Shape → ℕ → Problem

noncomputable def lweDecision : FrozenFamily where
  Shape := LWERegime
  problem θ κ := (LWE (θ.params κ)).problem

noncomputable def lweSearch : FrozenFamily where
  Shape := LWERegime
  problem θ κ := (SearchLWE (θ.params κ)).problem

noncomputable def ringLWEDecision : FrozenFamily where
  Shape := RingLWERegime
  problem θ κ := (RingLWE (θ.params κ)).problem

noncomputable def ringLWESearch : FrozenFamily where
  Shape := RingLWERegime
  problem θ κ := (SearchRingLWE (θ.params κ)).problem

noncomputable def moduleLWEDecision : FrozenFamily where
  Shape := ModuleLWERegime
  problem θ κ := (ModuleLWE (θ.params κ)).problem

noncomputable def moduleLWESearch : FrozenFamily where
  Shape := ModuleLWERegime
  problem θ κ := (SearchModuleLWE (θ.params κ)).problem

noncomputable def circularRingLWEDecision : FrozenFamily where
  Shape := CircularRingLWERegime
  problem θ κ := (CircularRingLWE (θ.params κ)).problem

/-! ### Syntactic ceiling envelopes and `HasRegime` instances -/

/-- Coarse information-theoretic degree ceiling for `LatticeProfile`, allowing `sigaba problem`
declarations over frozen lattice regimes to omit inline `strength` clauses while deferring actual
attack-derived eligibility to `AssumptionLedger`. -/
def LatticeProfile.envelope (p : LatticeProfile) : Growth :=
  let deg : ℕ := p.dim.d.num.natAbs + p.logq.d.num.natAbs + p.eta.d.num.natAbs + 2
  { c := 1
    d := (deg : ℚ)
    e := 0
    c_pos := by norm_num
    growing := Or.inl (by exact_mod_cast (by omega : 0 < deg)) }

instance : DSL.LedgerManaged LWERegime where
  envelope θ := θ.profile.envelope

instance : DSL.LedgerManaged RingLWERegime where
  envelope θ := θ.profile.envelope

instance : DSL.LedgerManaged ModuleLWERegime where
  envelope θ := θ.profile.envelope

instance : DSL.LedgerManaged CircularRingLWERegime where
  envelope θ := θ.profile.envelope

instance : DSL.HasRegime LWE.Params where
  Regime := LWERegime
  params := LWERegime.params

instance : DSL.HasRegime RingLWE.Params where
  Regime := RingLWERegime
  params := RingLWERegime.params

instance : DSL.HasRegime ModuleLWE.Params where
  Regime := ModuleLWERegime
  params := ModuleLWERegime.params

instance : DSL.HasRegime CircularRingLWE.Params where
  Regime := CircularRingLWERegime
  params := CircularRingLWERegime.params

end SigabaNeo.Lattices.Regimes
