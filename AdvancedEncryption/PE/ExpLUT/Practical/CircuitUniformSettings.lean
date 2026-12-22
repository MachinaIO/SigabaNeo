import PE.ExpLUT.Practical.CircuitUniformReader
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Calibrated
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet
open FixedPoint SpectralSampler PreimageSampling
open ExpLUTSaved.KeyNet (Static Limits WideEnough raw raw_decode height assembled)
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {p : Params} {J : InputData p}
variable {S : Type} {G H : Ctx S} {k m n u v : ℕ}

open Param (Pins bits init pins FrameP Rotation)
open ExpLUTSaved.CDT (inv shift)
variable {α β : Type} {b : ℕ}

namespace Setting

def rotation (r : Setting J) : Rotation J :=
  ⟨r.source.data.roots,fun j i => ((Rotation.given r.source).fits j i).trans r.cap⟩

theorem same (r : Setting J) (j i : Fin p.n) :
    r.rotation.profile.roots j i = r.profile.roots j i :=
  Complex.ext (r.pack.cert.re j i) (r.pack.cert.im j i)

theorem coeff (r : Setting J) {x : ℤ}
    (l : x ∈ [r.pack.data.baseQ,r.pack.data.alphaQ,r.pack.data.crossQ,r.pack.data.bottomQ]) :
    x.natAbs.size ≤ J.data.bits := by
  have a : x.natAbs.size ≤ r.pack.data.coeffBits :=
    Finset.le_sup (f := fun z : ℤ => z.natAbs.size) (List.mem_toFinset.mpr l)
  rw [pack_eq] at a
  exact (a.trans (by unfold KeyNet.Data.bits; omega : r.source.data.coeffBits ≤ r.source.data.bits)).trans r.cap

end Setting

structure Request (J : InputData p) (k : ℕ) where
  spec : Adjustable.Spec k
  r : Setting J
  g : BlockSampler.Factors

namespace Request

def format (J : InputData p) (k : ℕ) :=
  join (Adjustable.wireSpec (k := k)) (join (Rotation.wire (J := J))
    (join (realPins J.data.bits)
    (join (realPins J.data.bits)
    (join (realPins J.data.bits)
    (join (realPins J.data.bits)
    (join (scalePins J.data.bits)
    (join (matrix p J.data.bits)
    (join (Variable.bankPins) (Variable.bankPins)))))))))

def values (d : Request J k) :=
  (d.spec,d.r.rotation,d.r.pack.data.baseQ,d.r.pack.data.alphaQ,d.r.pack.data.crossQ,
    d.r.pack.data.bottomQ,d.r.round,d.r.digit,d.r.bank,d.g)

def wire (d : Request J k) := format J k d.values

def fields (J : InputData p) (k m n : ℕ) :
    Seen (init m n wire) (format J k) (fun t : FrameP (Request J k) m n => t.1.values) :=
  pins wire

def raw (J : InputData p) (k m n : ℕ) :
    Adjustable.Input (init m n wire) (fun t : FrameP (Request J k) m n => t.1.spec) :=
  Adjustable.readSpec (fields J k m n).left

def second (J : InputData p) (k m n : ℕ) :
    Variable.Bank (init m n wire) (fun t : FrameP (Request J k) m n => t.1.g) :=
  Variable.readBank (fields J k m n).right.right.right.right.right.right.right.right.right

def read (J : InputData p) (k m n : ℕ) :
    Wires J.working (init m n wire) (fun t : FrameP (Request J k) m n => t.1.r) := by
  have w := fields J k m n
  have le : J.data.bits ≤ J.working := Precision.room
  have f : Variable.Bank (init m n wire) (fun t : FrameP (Request J k) m n => t.1.r.bank) :=
    Variable.readBank w.right.right.right.right.right.right.right.right.left
  refine ⟨?_,?_,?_,?_,?_,f,?_,?_,le⟩
  · intro j i
    simp only [←Setting.same]
    exact Param.rootW le (g := fun t : FrameP (Request J k) m n => t.1.r.rotation) w.right.left j i
  · exact realWord le (fun t => t.1.r.coeff (x := t.1.r.pack.data.baseQ) (by simp))
      (fun t => t.1.r.pack.cert.base) w.right.right.left
  · exact realWord le (fun t => t.1.r.coeff (x := t.1.r.pack.data.alphaQ) (by simp))
      (fun t => t.1.r.pack.cert.alpha) w.right.right.right.left
  · exact realWord le (fun t => t.1.r.coeff (x := t.1.r.pack.data.crossQ) (by simp))
      (fun t => t.1.r.pack.cert.cross) w.right.right.right.right.left
  · exact realWord le (fun t => t.1.r.coeff (x := t.1.r.pack.data.bottomQ) (by simp))
      (fun t => t.1.r.pack.cert.bottom) w.right.right.right.right.right.left
  · exact controlWord (fun t => t.1.r.round_bound) f w.right.right.right.right.right.right.left
  · intro e
    exact controlWord (fun t => t.1.r.digit_bound e) f (scaleAt w.right.right.right.right.right.right.right.left e)

end Request
end ExpLUTSaved.Uniform.Calibrated
