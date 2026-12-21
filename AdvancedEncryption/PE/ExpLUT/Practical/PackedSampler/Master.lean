import PE.ExpLUT.Practical.PackedSampler.Indexed

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

open PackedRing (master trapParams)
variable {f : Factors} {words : List Bool}

/-- The signed CPU master before casting to the composite modulus. -/
def decoded (f : Factors) (words : List Bool) : Master := fun i =>
  (gaussian (trapParams f) words (i*db)).getD 0

theorem actual_master (h : master f words=some I.T) :
    MasterOf (decoded f words) I := by
  intro i k j
  have he := PackedRing.gather_at (PackedRing.gather_at h i) k
  rw [noisePoly,ite_eq_right (by decide +kernel : calendar.sigmaT ≠ 0)] at he
  have hz := PackedRing.gather_at he j
  simp only [bind,Option.bind_eq_some_iff,Option.any,Option.some.injEq,Bool.false_eq_true,ite_false] at hz
  obtain ⟨z,hz,hv⟩ := hz
  have hb := PackedRing.gaussian_bound (f:=f) hz
  have hq : 100<calendar.q := by decide +kernel
  let : NeZero calendar.q := PackedRing.q_zero
  have hh : (z : ZMod calendar.q).valMinAbs=z :=
    (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,by have := abs_le.mp hb;omega,by have := abs_le.mp hb;omega⟩
  rw [decoded,Nat.add_mul]
  erw [hz,← hv,hh];rfl

theorem master_word (h : master f words=some I.T) (i : Fin M) (k : Fin K) (r : Coeff) :
    |decoded f words ((i.val*K+k.val)*N+r.val)|≤48 ∧
    ((i.val*K+k.val)*N+r.val)*db=(i.val*K*noiseWords+(k.val*N+r.val)*triples)*64 := by
  rw [actual_master h]
  refine ⟨PackedRing.master_bound h i k r,?_⟩
  change _ * (384*64) = _
  unfold noiseWords triples
  ring

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
