import PE.ExpLUT.Practical.CircuitUniformSpecialization

/-! Two runtime interfaces. In both cases the same finite interpreter
and clock coefficients work for every admissible architecture. The
specialized transition rules are computed by Virtual.transition. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Portable
open Batch Batch.Macro Turing.MultiTapeTM
open ExpLUTSaved.Uniform.KeyNet (InputData)
open BlockSampler
open FinitePE
open Calibrated (Request)
open RationalTape (Job describe encWork)
open Virtual (staged data Certified Charges)
variable {p : Params} {J : InputData p} {f : Factors}
  (h : Fits p) (z : Initialized J.profile f) (k : ℕ)
variable {S : Type} [Finite S] {tapes c e u v : ℕ}
  (tm : MultiTapeTM tapes Bool S)

abbrev encPlatform := encPair encShape RationalTape.encLayout
def platform := (shape h z k,describe p J.data.bits k)
def firmware := data encPlatform (platform h z k)
def direct := data encShape (shape h z k)

abbrev RationalCompiler (tm : MultiTapeTM tapes Bool S) (c e u v : ℕ) :=
  Certified tm c e u v encPlatform encWork generate
abbrev RegisterCompiler (tm : MultiTapeTM tapes Bool S) (c e u v : ℕ) :=
  Certified tm c e u v encShape Calibrated.encTask compile

theorem rational :
    ∃ (tapes : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM tapes Bool S)
      (c e u v : ℕ), RationalCompiler tm c e u v :=
  Virtual.specialize machine
theorem registers :
    ∃ (tapes : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM tapes Bool S)
      (c e u v : ℕ), RegisterCompiler tm c e u v :=
  Virtual.specialize effective

variable {k : ℕ} {tm : MultiTapeTM tapes Bool S}

theorem installed (a : RationalCompiler tm c e u v) (x : Job J k) (n : ℕ)
    (l : x.publicTape.length ≤ n) :
    let M := staged tm c e (firmware h z k) n
    M.Deterministic ∧ M.run x.publicTape = PMF.pure (x.image h z) ∧
    Assembler.Implements (x.image h z) (x.target h) := by
  refine ⟨Machine.deterministic_ofTM _ _,?_,x.correct h z⟩
  have y := a.exact_run (platform h z k) x.args n l
  rw [show generate (platform h z k,x.args) = x.image h z from shape_eq h z k _] at y
  exact y

theorem installed_registers (a : RegisterCompiler tm c e u v)
    {t : ℕ} (H : Fits (Depth.atDepth p t)) (x : Request J k) (q : Query) (n : ℕ)
    (l : (Calibrated.encTask (Calibrated.input t x q)).length ≤ n) :
    let M := staged tm c e (direct h z k) n
    let B := Calibrated.generate h z k (Calibrated.input t x q)
    M.Deterministic ∧
    M.run (Calibrated.encTask (Calibrated.input t x q)) = PMF.pure B ∧
    Assembler.Implements B (Calibrated.target H x q) := by
  refine ⟨Machine.deterministic_ofTM _ _,?_,Calibrated.implements h z H x q⟩
  have y := a.exact_run (shape h z k) (Calibrated.input t x q) n l
  unfold compile at y
  dsimp only at y
  rwa [shape_eq] at y

namespace Size
variable {P : ℕ → Params} (H : ∀ i, Fits (P i))
  {J : ∀ i, InputData (P i)} {f : ℕ → Factors} (z : ∀ i, Initialized (J i).profile (f i))
  {L : ℕ → ℕ} {d : ℕ} {X : ∀ i, Job (J i) (L i)}

theorem installed_cost (a : RationalCompiler tm c e u v) (g : Growth P J L X d) :
    let M := fun i => staged tm c e (firmware (H i) (z i) (L i)) (X i).publicTape.length
    Charges M (6*d) e ∧
      Assembler.Budget (fun i => (X i).image (H i) (z i)) (6*d*v) := by
  have b := a.family (X := args H z X) (size H z g)
  have e : (fun i => generate (args H z X i)) = (fun i => (X i).image (H i) (z i)) := by
    funext i
    exact shape_eq _ _ _ _
  rw [e] at b
  exact b

theorem register_cost (a : RegisterCompiler tm c e u v)
    (l : PolyCost L d) (j : PolyCost (fun i => (J i).data.bits) d)
    (trap : PolyCost (fun i => scale (P i).sigmaT) d) (err : PolyCost (fun i => scale (P i).sigmaChi) d)
    {t : ℕ → ℕ} (s : ∀ i, Request (J i) (L i)) (x : ℕ → Query)
    (ht : PolyCost t d) (hr : PolyCost (fun i => (x i).2.2) d) :
    let I := fun i => Calibrated.input (t i) (s i) (x i)
    let M := fun i => staged tm c e (direct (H i) (z i) (L i)) (Calibrated.encTask (I i)).length
    Charges M (6*d) e ∧
      Assembler.Budget (fun i => Calibrated.generate (H i) (z i) (L i) (I i)) (6*d*v) := by
  let w := fun i => source (H i) (z i) (t i) (s i) (x i)
  have b := a.family (X := w) (length H z l j trap err s x ht hr)
  have r : (fun i => compile (w i)) =
      (fun i => Calibrated.generate (H i) (z i) (L i) (Calibrated.input (t i) (s i) (x i))) := by
    funext i
    exact shape_eq _ _ _ _
  rw [r] at b
  exact b

end Size

end Portable
end ExpLUTSaved.Uniform
