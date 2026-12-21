import PE.ExpLUT.Practical.FastWords.Complex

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

def narrow (x : Q) : Prop := x.mag.hi.val < 2^63
def storeOK (x : C) := x.valid ∧ narrow x.re ∧ narrow x.im

def store (x : Q) : Mag :=
  ⟨x.mag.lo,limb (x.mag.hi.val ||| if x.neg then 2^63 else 0)⟩
def load (a : Mag) : Q :=
  Q.raw (limb (a.hi.val &&& (2^63-1))) a.lo (decide (a.hi.val >>> 63 ≠ 0))

structure Packed where
  re : Mag
  im : Mag

def write (x : C) : Packed := ⟨store x.re,store x.im⟩
def read (a : Packed) : C := ⟨load a.re,load a.im⟩

theorem Rep.narrowRep {x : Q} {a : ℝ} (h : Rep x a) (ha : |a| < 2^63) : narrow x := by
  obtain ⟨z,h,rfl⟩ := h
  have ht := in_range ha
  rw [← h.mag,FixedPoint.Limbs.Pair.val] at ht
  unfold narrow
  unfold FixedPoint.Limbs.radix at *
  omega

theorem Rel.store {x : C} {a : ℂ} (h : Rel x a) (ha : ‖a‖ < 2^63) : storeOK x :=
  ⟨h.valid,h.re.narrowRep ((Complex.abs_re_le_norm _).trans_lt ha),
    h.im.narrowRep ((Complex.abs_im_le_norm _).trans_lt ha)⟩

theorem limb_val {a : ℕ} (h : a < R) : (limb a).val = a := Nat.mod_eq_of_lt h

theorem load_store {x : Q} (h : narrow x) : load (store x) = Q.make x.mag x.neg False := by
  unfold narrow at h
  have he : (store x).hi.val = x.mag.hi.val + if x.neg then 2^63 else 0 := by
    unfold store
    cases x.neg
    · simp only [Bool.false_eq_true,ite_false,Nat.or_zero,add_zero]
      exact limb_val x.mag.hi.isLt
    · simp only [ite_true,Nat.or_two_pow_eq_add_of_lt h]
      exact limb_val (by unfold R FixedPoint.Limbs.radix;omega)
  have hs : decide ((store x).hi.val >>> 63 ≠ 0) = x.neg := by
    rw [he,Nat.shiftRight_eq_div_pow]
    cases x.neg <;> simp;omega
  have hu : limb ((store x).hi.val &&& (2^63-1)) = x.mag.hi := by
    apply Fin.ext
    rw [he,Nat.and_two_pow_sub_one_eq_mod,limb_val ((Nat.mod_lt _ (by positivity)).trans
      (show 2^63 < R by decide))]
    split <;> omega
  rw [load,hs,hu]
  rfl

theorem Rep.reload {x : Q} {a : ℝ} (h : Rep x a) (hn : narrow x) : Rep (load (store x)) a := by
  rw [load_store hn]
  exact ⟨_,make_good _ _ id,h.value⟩

theorem Rel.reload {x : C} {a : ℂ} (h : Rel x a) (hs : storeOK x) :
    Rel (read (write x)) a := ⟨h.re.reload hs.2.1,h.im.reload hs.2.2⟩

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
