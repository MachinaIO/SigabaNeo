import PE.ExpLUT.Practical.FastWords.Pack
import PE.ExpLUT.Practical.FastWords.Spans
import PE.ExpLUT.Practical.FastWords.Scale

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

open Source
structure Config (d : ℕ) (I : Input p) (P : Profile p) (w : Inputs) : Prop where
  fit : ∃ e, Plan p d e
  lo : 16 ≤ p.n
  hi : d ≤ 14
  bits : SpectralSampler.bits P = 64
  surrogate : Surrogate P
  words : Loaded w P
  certificate : Checked d I P
  energy : rawEnergy I.T ≤ 116000^2

variable {w : Inputs}

theorem Config.scale (c : Config d I P w) : ScaleRep (scales w) P :=
  (scale_correct c.words c.bits c.certificate.scale).2

theorem Config.bound (c : Config d I P w) : Ranges d I P := c.certificate.ranges

def trapC (d : ℕ) (T : Trap p) (j : Fin p.n) (k : Fin p.tau) (i : Fin p.mBar) :=
  forward d (fun l => realC (Q.int (T i k l).valMinAbs)) j

theorem trap_int (c : Config d I P w) (i : Fin p.mBar) (k : Fin p.tau) (l : Fin p.n) :
    (I.T i k l).valMinAbs.natAbs < 2^63 := by
  have h := trap_input I.T c.energy i k l
  rw [trapRow,← Int.cast_abs,← Int.natCast_natAbs] at h
  have : (I.T i k l).valMinAbs.natAbs ≤ 116000 := by exact_mod_cast h
  omega

theorem trap_rel (c : Config d I P w) (j : Fin p.n) (k : Fin p.tau) (i : Fin p.mBar) :
    Rel (trapC d I.T j k i) (slots d I.T j k i) := by
  obtain ⟨_,a⟩ := c.fit
  exact forward_rel a c.hi (c.bound.trap i k) (by norm_num)
    (fun l => real_rel (repInt ((trap_int c i k l).trans (by decide)))) j

theorem trap_store (c : Config d I P w) (j : Fin p.n) (k : Fin p.tau) (i : Fin p.mBar) :
    storeOK (trapC d I.T j k i) :=
  (trap_rel c j k i).store ((c.bound.slots_packed j k i).trans_lt (by norm_num))

def trapScratch (d : ℕ) (T : Trap p) (j : Fin p.n) (k : Fin p.tau) (i : Fin p.mBar) :=
  read (write (trapC d T j k i))

theorem scratch_rel (c : Config d I P w) (j : Fin p.n) (k : Fin p.tau) (i : Fin p.mBar) :
    Rel (trapScratch d I.T j k i) (slots d I.T j k i) :=
  (trap_rel c j k i).reload (trap_store c j k i)

def whiteC (z : ℤ) := realC ((Q.int z).times (fraction (limb (2^16))))

theorem white_rel {z : ℤ} (hz : z.natAbs < 2^63) :
    Rel (whiteC z) (decode 48 z) := by
  have h := int_good (a := z) (hz.trans (by decide))
  have g : Good (fraction (limb (2^16))) (2^16) := by
    rw [← show ((limb (2^16)).val:ℤ) = 2^16 by decide]
    exact (frac_rep _).good
  have e : mul 64 (z*rawOne) (2^16) = z * 2^16 := by
    rw [mul,rawOne,mul_right_comm,Int.mul_tdiv_cancel _ (by norm_num : (2:ℤ)^64 ≠ 0)]
  have hu : FitsZ (mul 64 (z*rawOne) (2^16)) := by
    rw [e,FitsZ,Int.natAbs_mul]
    norm_num [limit,R,FixedPoint.Limbs.radix]
    omega
  refine real_rel ⟨_,h.times g hu,?_⟩
  rw [e,decode,decode]
  push_cast
  ring

def whiteFFT (d : ℕ) (P : Profile p) (x : Seeds P) (i : SpectralSampler.Row p) :=
  forward d (fun l => whiteC (x (index i l)).valMinAbs)

theorem seed_int (h : Surrogate P) (x : Seeds P) (i : Seed p) :
    (x i).valMinAbs.natAbs < 2^63 := by
  let _ : NeZero (2*P.seedCut+1) := ⟨by omega⟩
  have hx := ZMod.natAbs_valMinAbs_le (x i)
  have := h.seed
  omega

theorem white_fft (c : Config d I P w) (x : Seeds P) (i : SpectralSampler.Row p) (j : Fin p.n) :
    Rel (whiteFFT d P x i j) (seedQ d P x i j) := by
  obtain ⟨_,a⟩ := c.fit
  refine forward_rel a c.hi (c.bound.white x i) (by norm_num) ?_ j
  intro l
  rw [seedRow,c.surrogate.whiteGrid]
  exact white_rel (seed_int c.surrogate x _)

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
