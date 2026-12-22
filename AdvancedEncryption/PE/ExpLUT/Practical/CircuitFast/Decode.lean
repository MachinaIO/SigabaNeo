import PE.ExpLUT.Practical.CircuitKeyComplete
import PE.ExpLUT.Practical.Reliability.FastKey

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v d : ℕ} {α β : Type}
variable {p : Params} {P : Profile p} {f : BlockSampler.Factors}
  {X : S → Seeds P} {A : S → Input p} {c : S → List Bool}

open FastTransform

/-- The integer LDL uses the positive part before sqrt. This equality
also covers negative pivots and the total zero-divisor branch. -/
theorem lower_all (hf : bits P = 64) (d : ℕ) (A : Input p) (j : Fin p.n)
    (i k : Fin p.mBar) : readC (rawLower d A P j i k) = lowerQ d A P j i k := by
  have he := read_ldl d A hf j
  rw [lowerQ,← he]
  simp only [rawLower,IntegerLDL.scaled,IntegerLDL.roots,read_scale,raw_root,
    LDL.scaled,IntegerLDL.factors]

theorem applied_all (hf : bits P=64) (hg : P.grid=48) (d : ℕ) (A : Input p)
    (x : Seeds P) (i : SpectralSampler.Row p) :
    unpackRow (rawApply d A P x i) = applyQ d A P (seedQ d P x) i := by
  funext j
  cases i with
  | inl i =>
    rw [through_diagonal]
    simp only [unpackRow,rawApply,read_plus,read_scale,read_sum,read_mul,read_trap,read_seed d hg,
      lower_all hf,read_cross hf,scaledPart,trapPart]
  | inr k =>
    simp only [unpackRow,rawApply,read_scale,read_seed d hg,read_bottom hf,applyQ]

theorem centers_all (hf : bits P=64) (hg : P.grid=48) (d : ℕ) (A : Input p) :
    rawCenters d A P = centersQ d A P := by
  funext x i
  rw [rawCenters,raw_center,applied_all hf hg,centersQ]

end
end ExpLUTSaved.KeyNet.Fast
