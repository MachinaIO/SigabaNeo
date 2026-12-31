import PE.ExpLUT.Samplers
import PE.ExpLUT.MP12.Trapdoor
import SigabaNeoStd.Lattices.Trapdoor.MP12.WideRing
import SigabaNeoStd.Lattices.Trapdoor.MP12.Tape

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

def scalarLaw (X : ℕ) := (coins (Dyadic.tapeBits X)).map (Dyadic.readTape X)

def coeff (D : Dims) (X : ℕ) (cs : List Bool) : ZMod D.q := (Dyadic.readTape X cs : ZMod D.q)

def perturb (D : Dims) (X : ℕ) : PMF (Keyt D) :=
  Wide.perturbation (KColt D) D.N D.q (scalarLaw X)

set_option maxRecDepth 4000

/-- The coefficient law is independent of the enumeration used by the circuit. -/
theorem perturb_pi (D : Dims) (X : ℕ) :
    perturb D X =
      (PMF.pi fun _ : KColt D × Fin D.N ↦ (coins (Dyadic.tapeBits X)).map (coeff D X)).map
        famCoeffs.symm := by
  let e := Fintype.equivFin (KColt D × Fin D.N)
  let cast := fun z : ℤ ↦ (z : ZMod D.q)
  let p := vector fun _ : Fin (flatRows (KColt D) D.N) ↦ scalarLaw X
  have he : p.map (fun z i ↦ cast (z i)) =
      PMF.pi fun _ : Fin (flatRows (KColt D) D.N) ↦ (coins (Dyadic.tapeBits X)).map (coeff D X) := by
    unfold p
    rw [vector_map, vector_pi, scalarLaw, PMF.map_comp]
    rfl
  rw [← pi_comp_equiv _ e, ← he, PMF.map_comp, PMF.map_comp]
  rfl

theorem perturb_coins (D : Dims) (X : ℕ) {n : ℕ} (e : KColt D × Fin D.N ≃ Fin n) :
    perturb D X = (coins (n * Dyadic.tapeBits X)).map fun cs ↦
      famCoeffs.symm fun i ↦ coeff D X (block (Dyadic.tapeBits X) cs (e i)) := by
  rw [perturb_pi, ← coins_map_blocksE e, PMF.map_comp]
  rfl

variable (D : Dims) {κ : ℕ} (pk : MPKt D κ) (F : BP (Pos κ))

def correction (T : TrapMatrix D) (v : Fin (setting D).E.W → Rg D) : Keyt D :=
  T *ᵥ decK D v

def finish (T : TrapMatrix D) (p : Keyt D) : Keyt D :=
  p + correction D T (keyTarget pk - keyMat (helperMap D) pk F *ᵥ p)

def finiteLaw (X : ℕ) (T : TrapMatrix D) := (perturb D X).map (finish D pk F T)

def realLaw (X : ℕ) (msk : MSKt D κ) (F : BP (Pos κ)) :=
  finiteLaw D msk.mpk F X (realX msk.T)

def simulator (Rh : SimMat (Wb D) (Jh D) (setting D)) :=
  simXFull (helperMap D) (h1Of pk) (keyPK (helperMap D) pk F) Rh

def simLaw (X : ℕ) (Rh : SimMat (Wb D) (Jh D) (setting D)) :=
  finiteLaw D pk F X (simulator D pk F Rh)

theorem correction_syn {T : TrapMatrix D} (hx : IsTrap (helperMap D) pk F T)
    (v : Fin (setting D).E.W → Rg D) :
    keyMat (helperMap D) pk F *ᵥ correction D T v = v :=
  (keyMat_mulVec_trap hx _).trans (decK_gadZ D v)

end AdvancedCryptography.ExpLUT.MP12
end
