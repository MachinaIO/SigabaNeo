import PE.ExpLUT.Practical.CircuitUniformSlots

/-! Public input to a single body and to both sorts of retry tests. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Adjustable
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.KeyNet.Indexed (bin mag point load triple param mass_eq env_lt locate_le)
open Cslib.Probability
variable {S : Type} {G H : Ctx S} {k m n r u : ℕ} {p : Params}

open Variable (Header Bank bankPins readBank)
open Param (Rotation Pins pins bits init FrameP Spectrum rootW)
variable {J : InputData p}

def fields (k : ℕ) := 130+(len k+len k)
def wireSpec : Pins (Spec k) (fields k) := fun s =>
  Fin.addCases (m := 130) (fun i => (cap s.a).testBit i.val)
    (Fin.addCases (m := len k) (fun i => s.a.step.testBit i.val) (fun i => s.a.cutoff.testBit i.val))

def readSpec {A : S → Spec k} (b : ∀ i, Known G (fun t => wireSpec (A t) i)) :
    Input G A := by
  constructor
  · apply word_of_low (n := 130) (fun _ => cap_lt _)
    intro j l
    simpa only [wireSpec,Fin.addCases_left] using b (Fin.castAdd (len k+len k) (⟨j,l⟩ : Fin 130))
  · apply word_of_low (n := len k) (fun t => (A t).step)
    intro j l
    simpa only [wireSpec,Fin.addCases_right,Fin.addCases_left] using
      b (Fin.natAdd 130 (Fin.castAdd (len k) (⟨j,l⟩ : Fin (len k))))
  · apply word_of_low (n := len k) (fun t => (A t).limit)
    intro j l
    simpa only [wireSpec,Fin.addCases_right] using
      b (Fin.natAdd 130 (Fin.natAdd (len k) (⟨j,l⟩ : Fin (len k))))

structure Request (J : InputData p) (k : ℕ) extends Header J where
  spec : Spec k

namespace Request
def wire : Pins (Request J k) (fields k+(Rotation.count J + (70*64 + 70*64))) :=
  fun d => Fin.addCases (wireSpec d.spec) (Header.wire d.toHeader)

private theorem split {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) :
    List.ofFn (fun i => Fin.addCases (motive := fun _ => Bool) x y i) = List.ofFn x ++ List.ofFn y := by
  rw [List.ofFn_add]
  change List.ofFn (fun i => Fin.addCases (motive := fun _ => Bool) x y (Fin.castAdd n i)) ++ _ = _
  simp only [Fin.addCases_left,Fin.addCases_right]

theorem flat (d : Request J k) :
    bits wire d = bits wireSpec d.spec ++ bits Header.wire d.toHeader :=
  split _ _

def raw (J : InputData p) (k m n : ℕ) :
    Input (init m n wire) (fun t : FrameP (Request J k) m n => t.1.spec) := by
  apply readSpec
  intro i
  simpa only [wire,Fin.addCases_left] using pins (m := m) (n := n) (wire (J := J) (k := k))
    (Fin.castAdd (Rotation.count J + (70*64+70*64)) i)

def roots (J : InputData p) (k m n : ℕ) :
    Spectrum J.data.precision (init m n wire) (fun t : FrameP (Request J k) m n => t.1.rot) := by
  apply rootW (Nat.le_add_right _ _)
  intro i
  simpa only [wire,Header.wire,Fin.addCases_right,Fin.addCases_left] using
    pins (m := m) (n := n) (wire (J := J) (k := k))
      (Fin.natAdd (fields k) (Fin.castAdd (70*64+70*64) i))

def first (J : InputData p) (k m n : ℕ) :
    Bank (init m n wire) (fun t : FrameP (Request J k) m n => t.1.f) := by
  apply readBank
  intro i
  simpa only [wire,Header.wire,Fin.addCases_right,Fin.addCases_left] using
    pins (m := m) (n := n) (wire (J := J) (k := k))
      (Fin.natAdd (fields k) (Fin.natAdd (Rotation.count J) (Fin.castAdd (70*64) i)))
end Request
end Adjustable
end ExpLUTSaved.Uniform
