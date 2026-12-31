import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DotInner
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Cost

/-!
# The planes and pointwise bound shared by the digit and acceptance launches
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

noncomputable section

variable {b w : ℕ} {pub : Public w} {t : Secret w} {p : Generated.Coordinates w}

/-- The integer image `Xᵀ p` of a proposal. -/
abbrev image (t : Secret w) (p : Generated.Coordinates w) : Gates.DigitVector w :=
  (flatFin (rowX t))ᵀ *ᵥ p

/-- The eleven digit planes entering the dot products of round `k`. -/
abbrev planes (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) (k : ℕ) :=
  Planes.state (flatFin (rowX t)) (Decision.shift b) (image t p) k

variable (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
include gen hp

theorem product_le (k j : ℕ) (c : Fin (flatRows (Fin w) 1024)) :
    |image t p c * planes b t p k j c| ≤ 2^100 := by
  exact Dot.product_bound (Gates.image_fits (Lifting.image_bound gen hp))
    (Planes.fits_state (rowBound_le gen) (Decision.shift_le b) (Lifting.image_bound gen hp) k) j c

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
