import PE.ExpLUT.Dims
import SigabaNeoStd.Lattices.RingSampler

/-!
# The exact laws of the random choices of ExpLUT, from fair coins

Every random choice of the scheme at dimensions `D : Dim.Dims` is given twice: as a deterministic
function of a list of fair coins of a fixed length, and as the induced law
`(coins n).map f` (`coins n = Cslib.BitString.uniformList n`), with the coin count stated. Only
the first `n` coins are read (missing coins read as `false`), so every function is total.

**Bit order.** A block of `k` coins is read as a natural number **most significant bit first**
(`beVal`: coin `i` has weight `2^{k−1−i}`), matching the big-endian ports of the circuit. A ring
element with `N` coefficients of `k` coins each reads coefficient `j` from the coins
`[k j, k j + k)` (`block`); a family of `n` objects of `c` coins each reads object `j` from the
coins `[c j, c j + c)` (`coins_map_blocks`, `coins_map_blocksE`).

The laws (all ring elements in `Rg D = ℤ_q[X]/(X^N + 1)`, `q = 2^K − 1`):

* **uniform-ish ring elements** (`unifRing`, `N K` coins): each coefficient is `K` coins read as
  a number below `2^K`, cast to `ZMod q`; within `N / 2^K` of uniform (`closeTo_unifRingLaw`),
  and a family of `n` of them within `n N / 2^K` (`closeTo_unifFamLaw`);
* **trapdoor entries** (`bitRing`, `1` coin): the constants `0`, `1` (`bitRing_law`: the law
  `bitLaw` of `SigabaNeoStd.Lattices.BinarySampler`);
* **secret and errors** (`cbdRing`, `N · 2η` coins): coefficientwise `CBD(η)` with `η = eta = 16`
  (`cbdCoef_law`: `ModuleLWE.coeffLaw q (.cbd η)`, the frozen schedule's law);
* **flooding** (`floodRingOf`, `N f` coins): coefficients uniform below `2^f`
  (`floodRingOf_law`: `floodRing N q (2^f)`), with `f = floodBits S κ`;
* **key perturbations** use a finite tape per coefficient, with law `MP12.perturb`
  proved separately in `PE.ExpLUT.MP12.Gaussian`.
-/

namespace AdvancedCryptography.ExpLUT.Samplers

open SigabaNeo.Lattices Cslib Cslib.Probability Dim
open scoped ENNReal

export SigabaNeo.CoinBlocks (coins coins_eq bit block beVal beVal_lt coins_map_blocks)
export SigabaNeo.Lattices.RingSampler (cbdCoef)

variable (D : Dims)

/-! ### Samplers instantiated at the scheme dimensions -/

abbrev ringOf := RingSampler.ringOf D.N D.q
abbrev unifCoef := RingSampler.word D.q D.K
abbrev unifRing := ringOf D D.K (unifCoef D)
noncomputable abbrev unifRingLaw : PMF (Rg D) := RingSampler.mersenneLaw D.N D.K

theorem closeTo_unifRingLaw :
    CloseTo (unifRingLaw D) (PMF.uniformOfFintype (Rg D)) (D.N * ((2 : ℝ≥0∞) ^ D.K)⁻¹) :=
  RingSampler.closeTo_unifRingLaw D.N D.K

theorem closeTo_unifFamLaw (ι : Type) [Fintype ι] [DecidableEq ι] :
    CloseTo (PMF.pi fun _ : ι => unifRingLaw D) (PMF.uniformOfFintype (ι → Rg D))
      (Fintype.card ι * (D.N * ((2 : ℝ≥0∞) ^ D.K)⁻¹)) :=
  RingSampler.closeTo_unifFamLaw D.N D.K ι

abbrev bitRing := RingSampler.bitRing (Rg D)

theorem bitRing_law : (coins 1).map (bitRing D) = bitLaw := RingSampler.bitRing_law _

/-- The binomial parameter used for both secrets and errors. -/
def eta (_S _κ : ℕ) : ℕ := 16

abbrev cbdRing (η : ℕ) := ringOf D (η + η) (cbdCoef D.q η)
abbrev cbdRingCoins (η : ℕ) := D.N * (η + η)
noncomputable def cbdRingLaw (η : ℕ) : PMF (Rg D) := (coins (cbdRingCoins D η)).map (cbdRing D η)

theorem cbdRingLaw_eq (η : ℕ) :
    cbdRingLaw D η =
      (PMF.pi fun _ : Fin D.N => ModuleLWE.coeffLaw D.q (.cbd η)).map Negacyclic.ofCoeffs :=
  RingSampler.cbd_law D.N D.q η

abbrev floodCoef := RingSampler.word D.q
abbrev floodRingOf (f : ℕ) := ringOf D f (floodCoef D f)
abbrev floodRingCoins (f : ℕ) := D.N * f

/-! ### The key equation -/

/-- The short coordinates of a key. -/
abbrev PI := PIdx (Wb D) (Jh D) (setting D).τ (setting D).E.W

/-- The gadget coordinates of a key. -/
abbrev ZI := ZIdx (setting D).τ (setting D).E.W

/-- The decomposition of key generation: binary digits. -/
noncomputable def decK : (Fin (setting D).E.W → Rg D) → ZI D → Rg D := gadDec (S := setting D)

/-! ### The laws at `dims S κ` -/

section At

variable (S κ : ℕ)

/-- **The trapdoor law** at `dims S κ`: binary constants (`bitRing`, `1` coin). -/
noncomputable def χT : PMF (Rg (dims S κ)) := bitLaw

/-- **The secret law** at `dims S κ`: `CBD(η)` coefficients (`cbdRing`, `N · 2η` coins). -/
noncomputable def χs : PMF (Rg (dims S κ)) := cbdRingLaw (dims S κ) (eta S κ)

/-- **The error law** at `dims S κ`: `CBD(η)` coefficients (`cbdRing`, `N · 2η` coins). -/
noncomputable def χe : PMF (Rg (dims S κ)) := cbdRingLaw (dims S κ) (eta S κ)

/-- **The flooding law** at `dims S κ`: coefficients uniform below `2^{floodBits}`
(`floodRingOf`, `N · floodBits` coins). -/
noncomputable def χfl : PMF (Rg (dims S κ)) :=
  floodRing (dims S κ).N (dims S κ).q (2 ^ floodBits S κ)

theorem χfl_coins :
    (coins (floodRingCoins (dims S κ) (floodBits S κ))).map (floodRingOf (dims S κ) (floodBits S κ)) =
      χfl S κ :=
  RingSampler.flood_law _ _ _

theorem χs_coins : (coins (cbdRingCoins (dims S κ) (eta S κ))).map (cbdRing (dims S κ) (eta S κ)) =
    χs S κ := rfl

theorem χe_coins : (coins (cbdRingCoins (dims S κ) (eta S κ))).map (cbdRing (dims S κ) (eta S κ)) =
    χe S κ := rfl

theorem χT_coins : (coins 1).map (bitRing (dims S κ)) = χT S κ := bitRing_law _

end At

end AdvancedCryptography.ExpLUT.Samplers
