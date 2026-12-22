import PE.ExpLUT.Practical.CircuitUniformCalibratedBody

/-! Contiguous, addressable public parameter records. -/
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

def join (x : Pins α m) (y : Pins β n) : Pins (α × β) (m+n) :=
  fun d => Fin.addCases (x d.1) (y d.2)
def Seen (G : Ctx S) (w : Pins α m) (R : S → α) := ∀ i, Known G (fun t => w (R t) i)
variable {x : Pins α m} {y : Pins β n} {R : S → α × β}

def Seen.left (s : Seen G (join x y) R) : Seen G x (fun t => (R t).1) := by
  intro i
  simpa only [join,Fin.addCases_left] using s (Fin.castAdd n i)

def Seen.right (s : Seen G (join x y) R) : Seen G y (fun t => (R t).2) := by
  intro i
  simpa only [join,Fin.addCases_right] using s (Fin.natAdd m i)

theorem bits_join (x : Pins α m) (y : Pins β n) (d : α × β) :
    bits (join x y) d = bits x d.1 ++ bits y d.2 := by
  unfold Param.bits join
  rw [List.ofFn_add]
  change List.ofFn (fun i => Fin.addCases (motive := fun _ => Bool) (x d.1) (y d.2) (Fin.castAdd n i)) ++ _ = _
  simp only [Fin.addCases_left,Fin.addCases_right]

def realPins (b : ℕ) : Pins ℤ (b+b) :=
  fun d => Fin.addCases (m := b) (fun i => d.toNat.testBit i.val) (fun i => (-d).toNat.testBit i.val)

@[macro_inline] def realWord {d : S → ℤ} {x : S → ℝ} (l : b ≤ k)
    (h : ∀ t, (d t).natAbs.size ≤ b) (e : ∀ t, decode 64 (d t) = x t)
    (s : Seen G (realPins b) d) : RealW k G x := by
  have z (t : S) := Nat.size_le.mp (h t)
  refine ⟨d,⟨?_,?_,fun t => (z t).trans_le (Nat.pow_le_pow_right (by decide) l)⟩,e⟩
  · apply word_of_low (n := b) (fun t => by have := z t; omega)
    intro i f
    simpa only [realPins,Fin.addCases_left] using s (Fin.castAdd b ⟨i,f⟩)
  · apply word_of_low (n := b) (fun t => by have := z t; omega)
    intro i f
    simpa only [realPins,Fin.addCases_right] using s (Fin.natAdd b ⟨i,f⟩)

def choiceCount (b : ℕ) := 129+(b+9)
def scalePins (b : ℕ) : Pins CDT.Params (choiceCount b) := fun a =>
  Fin.addCases (m := 129) (fun i => (inv a).testBit i.val)
    (fun j : Fin (b+9) => decide (index a = j.val))

def controlWord {d : S → CDT.Params} (l : ∀ t, shift (d t) ≤ b)
    (w : Variable.Bank G (fun t => (d t).factors)) (s : Seen G (scalePins b) d) : Control b G d := by
  refine ⟨w,?_,?_,l⟩
  · apply word_of_low (n := 129) (fun _ => inv_lt _)
    intro i f
    simpa only [scalePins,Fin.addCases_left] using s (Fin.castAdd (b+9) ⟨i,f⟩)
  · intro j
    simpa only [scalePins,Fin.addCases_right] using s (Fin.natAdd 129 j)

def spread (p : Params) (b : ℕ) :=
  p.qPrimes.length * (p.n * (p.digitsPerLimb * choiceCount b))

def matrix (p : Params) (b : ℕ) : Pins (GPV.Event p → CDT.Params) (spread p b) := fun x i =>
  let (q,r) := (finProdFinEquiv (m := p.qPrimes.length) (n := p.n * (p.digitsPerLimb * choiceCount b))).symm i
  let (j,s) := (finProdFinEquiv (m := p.n) (n := p.digitsPerLimb * choiceCount b)).symm r
  let (d,t) := (finProdFinEquiv (m := p.digitsPerLimb) (n := choiceCount b)).symm s
  scalePins b (x (q,j,d)) t

def scaleAt {x : S → GPV.Event p → CDT.Params}
    (s : Seen G (matrix p b) x) (e : GPV.Event p) : Seen G (scalePins b) (fun t => x t e) := by
  intro i
  simpa [matrix] using s (finProdFinEquiv (e.1,finProdFinEquiv (e.2.1,finProdFinEquiv (e.2.2,i))))

end ExpLUTSaved.Uniform.Calibrated
