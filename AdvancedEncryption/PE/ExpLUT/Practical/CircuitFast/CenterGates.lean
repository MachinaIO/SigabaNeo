import PE.ExpLUT.Practical.CircuitFast.Inputs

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
open CoinLoader.Gates

/-- A closed, executable bit-vector program for one signed Q64.64 center. -/
def center (d : ℕ) (P : Profile p) (i : Coordinate p) :=
  coord d (trapArgs p) P (seedArgs P) i

theorem center_ok (h : FinitePE.Fits p) (d : ℕ) (I : Input p) (x : Seeds P) (i : Coordinate p) :
    (center d P i).value (assign I x) = rawCenters d I P x i := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  exact coord_ok (assign I x) (trapArgs_ok I x) (seedArgs_ok I x) d i

def centerGates (d : ℕ) (P : Profile p) (i : Coordinate p) := gates (center d P i)

/-- The atom tape contains input bits only. It is separate from the
KeyGen random tape. It supplies neither pivots nor derived values. -/
def centerInputs (d : ℕ) (I : Input p) (x : Seeds P) (i : Coordinate p) :=
  preload (graph (center d P i).term).aig (assign I x)

theorem centerGates_ok (h : FinitePE.Fits p) (d : ℕ) (I : Input p)
    (x : Seeds P) (i : Coordinate p) :
    eval [] (centerGates d P i) (centerInputs d I x i) =
      List.ofFn fun j : Fin ((center d P i).bits+1) =>
        (BitVec.ofInt ((center d P i).bits+1) (rawCenters d I P x i)).getLsbD j.val := by
  unfold centerGates centerInputs
  rw [gates_ok,center_ok h]

theorem centerGates_length (d : ℕ) (P : Profile p) (i : Coordinate p) :
    (centerGates d P i).length =
      3*(graph (center d P i).term).aig.decls.size + ((center d P i).bits+1) :=
  length _ _

end
end ExpLUTSaved.KeyNet.Fast.Emit
