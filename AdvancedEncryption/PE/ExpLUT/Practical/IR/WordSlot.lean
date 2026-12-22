import PE.ExpLUT.Practical.IR.WordAccumulation

/-! The direct odd-power embedding of signed trap coefficients and the lower Gram updates of peFactor. -/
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

open FastTransform SpectralSampler FixedPoint
open scoped ComplexConjugate

def denseSlot (P : Profile p) (I : Input p) (d : ℕ) (j : Fin p.n) : Slot where
  rows := p.mBar
  cols := p.tau
  length := p.n
  frequency := j
  inputs := coeff I
  roots := fun t => fromPair (rawRoots p.n d t)
  diagonal := fromInt (rawBase P)
  alpha := fromInt (rawAlpha P)

def directTrap (d : ℕ) (I : Input p) (j : Fin p.n) (k : Fin p.tau) (a : Fin p.mBar) :=
  sumC Finset.univ fun i : Fin p.n =>
    scaleC (rawRoots p.n d (((2*j.val+1)*i.val)%(2*p.n))) ((I.T a k i).valMinAbs * 2^64)

variable {P : Profile p} {I : Input p} {d : ℕ} {j : Fin p.n}

theorem row_limit (a : Fin p.mBar) (k : Fin p.tau) :
    a.val*p.tau+k.val < p.mBar*p.tau := by
  have e := Nat.mul_le_mul_right p.tau a.isLt
  rw [Nat.succ_mul] at e
  exact (Nat.add_lt_add_left k.isLt _).trans_le e

theorem forward_value (P : Profile p) (I : Input p) (d : ℕ) (j : Fin p.n)
    (k : Fin p.tau) (a : Fin p.mBar) :
    Aligned (value (denseSlot P I d j).forward (a.val*p.tau+k.val)) (directTrap d I j k a) := by
  rw [Slot.forward_value _ (row_limit a k),Slot.transform]
  refine sum_aligned _ _ ?_
  intro i
  simp only [denseSlot,Slot.phase]
  rw [coeff_exact I a k i]
  exact (fromPair_aligned _).scale (Scalar.int _)

theorem integer_decode (x : ℤ) : decode 64 (x*2^64) = (x:ℝ) := by
  unfold decode
  push_cast
  field_simp
  norm_num

theorem read_direct (hf : bits P = 64) (hr : P.roots = quantizedRoots p d)
    (I : Input p) (j : Fin p.n) (k : Fin p.tau) (a : Fin p.mBar) :
    readC (directTrap d I j k a) = block I P j k a := by
  simp only [directTrap,read_sum,read_scale,raw_roots,integer_decode,SpectralSampler.block,SpectralSampler.embed,hf,hr]
  rfl

def directEntry (P : Profile p) (I : Input p) (d : ℕ) (j : Fin p.n) (a b : Fin p.mBar) :=
  let t := directTrap d I j
  let g := sumC Finset.univ fun k => cmul (t k a) (IntegerLDL.adj (t k b))
  IntegerLDL.sub ⟨if a = b then rawBase P else 0,0⟩ (scaleC g (rawAlpha P))

theorem direct_entry (P : Profile p) (I : Input p) (d : ℕ) (j : Fin p.n) (a b : Fin p.mBar) :
    Aligned (gramMatrix (denseSlot P I d j) a b) (directEntry P I d j a b) := by
  let s := denseSlot P I d j
  let t := directTrap d I j
  have gram : Aligned (value (s.dot (value s.forward) a b))
      (sumC Finset.univ fun k => cmul (t k a) (IntegerLDL.adj (t k b))) :=
    sum_aligned _ _ fun k =>
      (forward_value P I d j k a).product (forward_value P I d j k b).adj
  have diag : Aligned ⟨if a.val = b.val then s.diagonal else zero,zero⟩
      ⟨if a = b then rawBase P else 0,0⟩ := by
    by_cases h : a = b
    · subst b; simp only [ite_true]; exact ⟨fromInt_scalar _,zero_scalar⟩
    · rw [ite_eq_right (mt Fin.ext h),ite_eq_right h]
      exact aligned_zero
  rw [gramMatrix,Slot.entry,value_seq,value_seq]
  exact diag.minus (gram.scale (fromInt_scalar _))

def directMatrix (P : Profile p) (I : Input p) (d : ℕ) (j : Fin p.n) : IntegerLDL.Mat p.mBar :=
  let u := directEntry P I d j
  fun a b => if a = b then ⟨(u a b).re,0⟩ else if b < a then u a b else IntegerLDL.adj (u b a)

theorem dense_tail (P : Profile p) (I : Input p) (d : ℕ) (j : Fin p.n) :
    Tail (gramMatrix (denseSlot P I d j)) 0 (directMatrix P I d j) := by
  constructor
  · intro i
    simp only [directMatrix,Nat.zero_add,ite_true]
    exact (direct_entry P I d j i i).re
  · intro i k lt
    simp only [directMatrix,Nat.zero_add,ite_eq_right lt.ne',ite_eq_left lt]
    exact direct_entry P I d j i k

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
