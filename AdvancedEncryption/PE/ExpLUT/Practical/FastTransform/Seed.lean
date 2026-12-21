import PE.ExpLUT.Practical.FastTransform.Model

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

def dec (d : ℕ) (I : Input p) (P : Profile p) (z : Seed p → ℤ) (i : Coordinate p) :=
  (centersQ d I P (residues P z) i : ℝ)/2^bits P

def Error (d : ℕ) (a : Accuracy) (I : Input p) (P : Profile p) (C : Transform p) :=
  ∀ z ∈ good (Seed p), let e := dec d I P z - C *ᵥ realVec z
                      e ⬝ᵥ e ≤ 2*a.c^2

variable [NeZero p.q]
theorem seed_law (d : ℕ) (I : Input p) (P : Profile p) (hg : P.grid = 48) :
    untruncated (fastScheme d I P) = (sphereLaw (Seed p) grid_pos).bind fun z =>
      (rounding P.roundingPos (dec d I P z)).map projectCol := by
  let _ : NeZero (2*P.seedCut+1) := ⟨by omega⟩
  have e : (fastScheme d I P).seedStd = grid := by simp [fastScheme,scheme, hg, grid]
  unfold untruncated perturb
  dsimp only
  rw [e]
  change (PMF.pi (fun _ : Seed p => noise (2*P.seedCut+1) grid)).bind
    (fun x => roundAll (centersQ d I P x) (fun a => CDT.roundIdeal (width_pos P.roundingPos) a (bits P))) = _
  rw [← sphereLaw_mod grid_pos, PMF.bind_map]
  apply congrArg
  funext z
  exact (round_project P.roundingPos (centersQ d I P (fun j => ↑(z j))) (bits P)).symm

theorem compare_centers (d : ℕ) (a : Accuracy) (I : Input p) (P : Profile p) (C : Transform p) (hg : P.grid = 48)
    (hu : 20.9 ≤ variance P.roundingStd) (hn : p.mB*p.n ≤ 2^24) (h : Error d a I P C) :
    CloseTo (untruncated (fastScheme d I P)) ((linearLaw grid_pos P.roundingPos C).map projectCol)
      (ENNReal.ofReal (0.155*a.c) + ENNReal.ofReal (1/2^96)) := by
  rw [seed_law d I P hg, linearLaw, PMF.map_bind]
  apply CloseTo.mono _ (add_le_add le_rfl (seed_tail (κ := Seed p) (by simpa [Seed] using hn)))
  refine bind_good _ fun z hz => ?_
  exact (midpoint_tv a P.roundingPos hu (by simpa [Coordinate, Params.mB] using hn)
    _ _ (h z hz)).map projectCol

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
