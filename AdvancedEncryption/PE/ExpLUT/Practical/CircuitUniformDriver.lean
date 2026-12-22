import PE.ExpLUT.Practical.CircuitUniformNumbering

/-! An executable generator constructor for arithmetic configurations.
Its interpreter is independent of the public parameters. The transition,
initial state and numerical clock are data of an actual Machine. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace RationalTape.Auto
open Turing.MultiTapeTM
open Portable (Shape encShape applyShape apply_pt shape)
open Portable.Size (Short bounded scale shape_size)
open BlockSampler FinitePE
open ExpLUTSaved.Uniform.KeyNet (InputData)
open Virtual (Certified staged)
open Job (ratioBits)
local notation "cn" => PolyCost.const
variable {P : ℕ → Params} (H : ∀ i, Fits (P i)) {d₀ : ℕ}
  {J : ∀ i, InputData (P i)} {f : ℕ → Factors} (z : ∀ i, Initialized (J i).profile (f i))
  {L : ℕ → ℕ} {X : ∀ i, Job (J i) (L i)}

structure Driver where
  hw : Device
  coefficient : ℕ
  degree : ℕ
  bound : ℕ
  exponent : ℕ
  verified : Compiler hw.model coefficient degree bound exponent

theorem available : Nonempty Driver := by
  obtain ⟨d,c,e,u,v,w⟩ := Device.obtain_device portable
  exact ⟨d,c,e,u,v,w⟩

namespace Driver
variable (d : Driver)
section
variable {p : Params} {J : InputData p} {f : Factors} {k : ℕ}
  (h : Fits p) (z : Initialized J.profile f)
def generator (k n : ℕ) : Machine :=
  d.hw.staged (Portable.direct h z k) d.coefficient d.degree n

theorem exact (x : Job J k) (r : Sized x) :
    Tables.Result (d.generator h z k) (publicWord x) (program h z x) (x.target h) :=
  Device.transfer (result h z d.verified x r)

theorem clock (k n : ℕ) :
    (d.generator h z k n).time =
      2*(d.coefficient*((Portable.direct h z k).length+n+1)^d.degree) := rfl

theorem description (k n : ℕ) :
    let s := Virtual.states d.hw.states (Portable.direct h z k).length
    (d.generator h z k n).descLen = 6*s*3^d.hw.tapes*(4+4*d.hw.tapes+s.size) := by
  dsimp only
  rw [generator,Device.desc_eq,Virtual.staged,Virtual.description,Nat.card_fin]

end

variable {g : ℕ}
theorem resources (g0 : Growth P J L X g) (a : ∀ i, Sized (X i)) :
    let M := fun i => d.generator (H i) (z i) (L i)
    let N := fun i => (publicWord (X i)).length
    let B := fun i => program (H i) (z i) (X i)
    PolyCost N g ∧ Virtual.Charges (fun i => M i (N i)) (6*g) d.degree ∧
    Assembler.Budget B (6*g*d.exponent) ∧
    ∀ i, Tables.Result (M i) (publicWord (X i)) (B i) ((X i).target (H i)) := by
  obtain ⟨len,cost,b,l⟩ := costs H z a d.verified g0
  exact ⟨len,d.hw.charges cost,b,fun i => Device.transfer (l i)⟩

end Driver

end RationalTape.Auto
end ExpLUTSaved.Uniform
