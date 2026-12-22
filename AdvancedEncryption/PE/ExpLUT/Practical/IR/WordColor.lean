import PE.ExpLUT.Practical.IR.WordMix

/-! Readback of every updated real and imaginary component and success of the joint in-place pass. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

open FixedPoint FastTransform

open SpectralSampler Source ConcreteTV ConcreteSpectral
open scoped ComplexConjugate Matrix
variable {P : Profile p} {I : Input p} {d : ℕ} {s γ K L U e : ℝ} {u : Output}


variable (w : Prepared P I d u) (o : OnlineDomain P I d)
    (x : Seeds P) (i : Row p) (j : Fin p.n)
include w o

theorem Prepared.color :
    Reads (u.color p.mBar p.tau p.n (value (device u P x).white) j (rowId i))
      (transformed I P x i j) := by
  rw [Output.color,Application.result,Application.entry,show (u.atSlot p.mBar p.tau j).rows = p.mBar from rfl]
  cases i with
  | inl a =>
    rw [row_left,ite_eq_left a.isLt]
    exact w.top o x j a
  | inr k =>
    rw [row_right,ite_eq_right (show ¬p.mBar + k.val < p.mBar by omega)]
    exact w.bottom o x j k

theorem Prepared.fits : (device u P x).Fits := by
  intro j hj a ha
  let i := finSumFinEquiv.symm (⟨a,ha⟩ : Fin (p.mBar+p.tau))
  have h : rowId (p:=p) i = a := by rw [rowId]; simp [i]
  have t := (w.color o x i ⟨j,hj⟩).clear.1
  rw [h] at t
  exact t

theorem Prepared.colored :
    Reads ((device u P x).colored (lane p.n j (rowId i))) (transformed I P x i j) := by
  change Reads ((device u P x).colored (lane (device u P x).length j (rowId i))) _
  rw [Online.color_lane (device u P x) j.isLt]
  exact w.color o x i j

theorem Prepared.physical :
    Reads ((value (device u P x).applyAll).matrix (lane p.n j (rowId i)))
      (transformed I P x i j) := by
  let s := device u P x
  have ok := s.apply_all.status.mpr (w.fits o x)
  have e := s.apply_all.result ok j j.isLt (rowId i) (finSumFinEquiv i).isLt
  exact (congrArg (fun z => Reads z (transformed I P x i j)) e).mpr (w.colored o x i j)

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
