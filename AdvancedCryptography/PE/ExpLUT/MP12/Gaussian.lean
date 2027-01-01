import PE.ExpLUT.Samplers
import PE.ExpLUT.MP12.Trapdoor
import SigabaNeoStd.Lattices.Trapdoor.MP12.FiniteRing

/-!
# Full Gaussian perturbations for the key equation

Each coefficient uses a disjoint tape. The public parameter X controls the
precision, the maximum number of trials, and the width. After completing
the perturbation, the only dependent step is the gadget correction.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.MP12

open Cslib Cslib.Probability SigabaNeo.Lattices SigabaNeo.Lattices.Trapdoor.MP12
open Dim Samplers
open scoped Matrix ENNReal

open Matrix

abbrev TrapMatrix (D : Dims) := Matrix (KColt D) (ZI D) (Rg D)

/-- The security schedule for the finite sampler. -/
def level (S κ : ℕ) := 14 * unit S κ

abbrev perturb (D : Dims) := Dyadic.perturb (KColt D) D.N D.q

variable (D : Dims) {κ : ℕ} (pk : MPKt D κ) (F : BP (Pos κ))

def finish (T : TrapMatrix D) (p : Keyt D) : Keyt D :=
  Wide.ringProject (keyMat (helperMap D) pk F) ((setting D).D.correction T) (keyTarget pk) p

def finiteLaw (X : ℕ) (T : TrapMatrix D) :=
  Dyadic.finiteLaw (keyMat (helperMap D) pk F) ((setting D).D.correction T) (keyTarget pk) X

def realLaw (X : ℕ) (msk : MSKt D κ) (F : BP (Pos κ)) :=
  finiteLaw D msk.mpk F X (realX msk.T)

def simulator (Rh : SimMat (Wb D) (Jh D) (setting D)) :=
  simXFull (helperMap D) (h1Of pk) (keyPK (helperMap D) pk F) Rh

def simLaw (X : ℕ) (Rh : SimMat (Wb D) (Jh D) (setting D)) :=
  finiteLaw D pk F X (simulator D pk F Rh)

end AdvancedCryptography.ExpLUT.MP12
end
