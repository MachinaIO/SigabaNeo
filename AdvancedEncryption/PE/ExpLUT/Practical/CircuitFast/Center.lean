import PE.ExpLUT.Practical.CircuitFast.Coefficients

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast.Emit
open Std Std.Tactic.BVDecide
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
variable {m n d w : ℕ}
open FastTransform
variable (σ : BVExpr.Assignment)
open PreimageSampling SpectralSampler
variable {p : Params} {P : Profile p} {I : Input p} {x : Seeds P}

def through (a : Fin n) (f : Fin n → Pair) :=
  total fun k => if k ≤ a then f k else .constant ⟨0,0⟩

theorem through_ok (a : Fin n) (f : Fin n → Pair) :
    Pair.read σ (through a f) =
      FastTransform.sumC (Finset.univ.filter (fun k => k ≤ a)) (fun k => Pair.read σ (f k)) := by
  rw [through,total_ok]
  simp only [FastTransform.sumC,Finset.sum_filter,apply_ite (Pair.read σ),Pair.constant_ok]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> split <;> rfl

def applyRow (d : ℕ) (t : TrapInput p) (P : Profile p) (v : SeedInput p)
    (i : SpectralSampler.Row p) (j : Fin p.n) :=
  let w := seed d v
  match i with
  | .inr k => (w (.inr k) j).scale (.lit (rawBottom P))
  | .inl a =>
    let z := total fun k => (trap d t j k a).times (w (.inr k) j)
    (z.scale (.lit (rawCross P))).plus (through a fun k =>
      (lower d t P j a k).times (w (.inl k) j))

def coord (d : ℕ) (t : TrapInput p) (P : Profile p) (v : SeedInput p) (i : Coordinate p) :=
  (inv d (applyRow d t P v i.1) i.2).re

variable {t : TrapInput p} {v : SeedInput p}
  (ht : ∀ a k i, (t a k i).value σ = (I.T a k i).valMinAbs)
  (hv : ∀ i, (v i).value σ = (x i).valMinAbs)
include ht hv

theorem apply_ok (d : ℕ) (i : SpectralSampler.Row p) :
    readVec σ (applyRow d t P v i) = rawApply d I P x i := by
  funext j
  cases i <;>
    simp only [readVec,applyRow,Pair.scale_ok,Pair.plus_ok,total_ok,through_ok,Pair.times_ok,
      seed_ok σ hv,lower_ok σ ht,trap_ok σ ht,ZExpr.lit_ok] <;> rfl

theorem coord_ok (d : ℕ) (i : Coordinate p) :
    (coord d t P v i).value σ = rawCenters d I P x i := by
  have h := inv_ok σ d (applyRow d t P v i.1)
  rw [apply_ok σ ht hv] at h
  exact congrArg IntegerLDL.Pair.re (congrFun h i.2)

end
end ExpLUTSaved.KeyNet.Fast.Emit
