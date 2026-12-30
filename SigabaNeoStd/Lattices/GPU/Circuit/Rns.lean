import SigabaNeoStd.Lattices.GPU.Circuit.Reduction
import SigabaNeoStd.Lattices.GPU.Run.ScaleRun
import SigabaNeoStd.Lattices.GPU.Run.BaseLiftRun
import SigabaNeoStd.Lattices.GPU.Run.CenteredLiftRun
import SigabaNeoStd.Lattices.GPU.Run.NegacyclicMulRun

/-! # RNS arithmetic on single limbs

Moduli and array sizes are static. The scalar for matrix scaling is
a separate input port passed through ABI parameter two. Every word of
every input is universally quantified.
-/
namespace SigabaNeo.Lattices.GPU.Rns
open Fixed.Unsigned (Word U64 Context)
open PtxSym SigabaNeo.Hardware

def matrixScale (p : RnsLimbParam) (h : rnsLimbFits p) :=
  binaryCircuit ⟨"MatrixScale", by decide⟩ (by decide : 0 < 1) h.1 h.1 fun c a k =>
    mulMod (modNormParams p.q) (a k) (c 0)

def scaleCall (p : RnsLimbParam) (scalar input : ByteArray) : Call 1 :=
  let m := modNormParams p.q
  ⟨singleThreadPtxConfig,
    [UInt64.ofNat p.N, UInt64.ofNat p.q, wordAt scalar 0, m.pow2s, m.s, m.d, m.v],
    fun _ => input, fun _ => 8*p.N, 0⟩

def matrixScaleGPU (p : RnsLimbParam) (h : rnsLimbFits p) :=
  let m := modNormParams p.q
  binaryWith (by decide : 0 < 1) h.1 h.1 rnsScaleArt (scaleCall p)
    fun c a k => mulRemWord64 m.pow2s m.s m.d m.v (a k) (c 0)

theorem matrixScale_correct (p : RnsLimbParam) (h : rnsLimbFits p) :
    (matrixScaleGPU p h).Correct (matrixScale p h) := by
  unfold matrixScaleGPU matrixScale
  dsimp only
  refine binary_with_correct rnsScale_ptx_decoded ?_
    (fun c a _ ha => rnsScale_ptx_terminates p h (wordAt c 0) (fun _ => a) ha)
    (fun c a x i _ => mulMod_value _ (a i) (c 0) x)
  intro c a _ ha
  have hn := h.2.1
  simp [scaleCall, Call.Fits, ha]
  omega

def baseLift (p : RnsConvParam) (h : rnsBaseLiftFits p) :=
  unaryCircuit ⟨"RnsBaseLift", by decide⟩ h.1 h.1 fun a k => rem (modNormParams p.qDst) (a k)

def baseLiftGPU (p : RnsConvParam) (h : rnsBaseLiftFits p) :=
  let m := modNormParams p.qDst
  unaryKernel h.1 h.1 rnsBaseLiftArt [UInt64.ofNat p.N, m.pow2s, m.s, m.d, m.v]
    fun a k => remWord64 m.pow2s m.s m.d m.v (a k)

theorem baseLift_correct (p : RnsConvParam) (h : rnsBaseLiftFits p) :
    (baseLiftGPU p h).Correct (baseLift p h) := by
  unfold baseLiftGPU baseLift
  dsimp only
  have hn := h.2.1
  refine unary_correct rnsBaseLift_ptx_decoded (by simp; omega)
    (fun a ha => rnsBaseLift_ptx_terminates p h a (ha 0)) ?_
  exact fun a x k _ => rem_value _ (a k) x

def centeredLift (p : RnsConvParam) (h : rnsCenteredLiftModFits p) :=
  unaryCircuit ⟨"RnsCenteredLift", by decide⟩ h.1 h.1 fun a k =>
    let u := a k
    let src := Word.lit (UInt64.ofNat p.qSrc)
    u.add (Word.choose ((u.add u).lt src) (.lit 0) ((Word.lit (UInt64.ofNat p.qDst)).sub src))

def centeredLiftGPU (p : RnsConvParam) (h : rnsCenteredLiftModFits p) :=
  unaryKernel h.1 h.1 rnsCenteredLiftModArt
    [UInt64.ofNat p.N, UInt64.ofNat p.qSrc, UInt64.ofNat p.qDst] fun a k =>
      rawCenteredLiftWord (UInt64.ofNat p.qSrc) (UInt64.ofNat p.qDst) (a k)

theorem centeredLift_correct (p : RnsConvParam) (h : rnsCenteredLiftModFits p) :
    (centeredLiftGPU p h).Correct (centeredLift p h) := by
  have hn := h.2.1
  refine unary_correct rnsCenteredLiftMod_ptx_decoded (by simp; omega)
    (fun a ha => rnsCenteredLiftMod_ptx_terminates p h a (ha 0)) ?_
  intro C a x k _
  simp only [Word.value_add, Word.value_sub, Word.value_lit, Word.value_choose,
    Word.value_lt, decide_eq_true_eq, rawCenteredLiftWord]

variable {C : Context}

/-- One strided negacyclic product. Only the public indices decide the sign. -/
def accumulate (p : RnsLimbParam) (a b : Wires C) (k : ℕ) : ℕ → U64 C
  | 0 => .lit 0
  | j+1 =>
    let z := accumulate p a b k j
    let i := if k < j then k + p.N - j else k - j
    let t := mulMod (modNormParams p.q) (b i) (a j)
    if k < j then subMod (UInt64.ofNat p.q) z t else addMod (UInt64.ofNat p.q) t z

theorem accumulate_value (p : RnsLimbParam) (a b : Wires C) (x : C.Input) (k n : ℕ) :
    (accumulate p a b k n).value x =
      let m := modNormParams p.q
      mulAccWords p.N k (UInt64.ofNat p.q) m.pow2s m.s m.d m.v
        (fun j => (a j).value x) (fun j => (b j).value x) n := by
  induction n with
  | zero => exact Word.value_lit 0 x
  | succ j ih =>
    by_cases hj : k < j <;>
      simp only [accumulate, mulAccWords, hj, ↓reduceIte, addMod_value, subMod_value,
        mulMod_value, ih, rawMulStepWord, decide_true, decide_false, Bool.false_eq_true]

def negacyclicMul (p : RnsLimbParam) (h : rnsLimbFits p) :=
  binaryCircuit ⟨"RnsNegacyclicMul", by decide⟩ h.1 h.1 h.1
    fun a b k => accumulate p a b k p.N

def negacyclicMulGPU (p : RnsLimbParam) (h : rnsLimbFits p) :=
  let m := modNormParams p.q
  binaryKernel h.1 h.1 h.1 rnsNegacyclicMulArt
    [UInt64.ofNat p.N, UInt64.ofNat p.q, m.pow2s, m.s, m.d, m.v]
    fun a b k => mulAccWords p.N k (UInt64.ofNat p.q) m.pow2s m.s m.d m.v a b p.N

theorem negacyclicMul_correct (p : RnsLimbParam) (h : rnsLimbFits p) :
    (negacyclicMulGPU p h).Correct (negacyclicMul p h) := by
  unfold negacyclicMulGPU negacyclicMul
  dsimp only
  have hn := h.2.1
  refine binary_correct rnsNegacyclicMul_ptx_decoded (by simp; omega)
    (rnsNegacyclicMul_ptx_terminates p h) ?_
  exact fun a b x k _ => accumulate_value p a b x k p.N

end SigabaNeo.Lattices.GPU.Rns
