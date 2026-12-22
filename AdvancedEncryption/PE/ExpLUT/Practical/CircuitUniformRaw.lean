import PE.ExpLUT.Practical.CircuitUniformFactorReplay
import PE.ExpLUT.Practical.CircuitUniformProfileMachines

/-! From the concrete public description to raw machine arguments. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Batch Variable FinitePE SpectralSampler BlockSampler
open Param (Rotation)
namespace Public
variable (D : Public) (c : D.Certificate)

def rawGenerator := Variable.generate c.fits D.schedule.indexedParams (D.init c)

theorem rawGenerator_pt : MultiTapeTM.ComputableTidilyInPolyTime (D.rawGenerator c) encTask
    MultiTapeTM.encBits :=
  Variable.generate_pt c.fits D.schedule.indexedParams (D.init c)

def header (s : Schedule) : Header (D.input c) :=
  ⟨Rotation.given (D.input c),D.table,D.init c,fun i => s.weights[i]⟩

def rawArgs (j : StageId) := Variable.input (D.header c D.schedule) (D.schedule.query j)

theorem rawArgs_length (j : StageId) :
    (encTask (D.rawArgs c j)).length = 2*((D.p.n*D.p.n)*(2*(2*D.data.bits)))+2*(70*64)+2*(70*64)+
      (D.schedule.extra+D.schedule.retries)+21 := input_length _ _

theorem rawParametric :
    Timed encTask (D.rawGenerator c) := timed (D.rawGenerator_pt c)

private theorem rawAlign (s : Schedule) (j : StageId) :
    Variable.target c.fits s.indexedParams (D.header c s) (s.query j) =
      ExpLUTSaved.Uniform.select (D.specCore c (D.input c).profile (D.init c) s) j := by
  unfold Variable.target Schedule.query header
  simp only [Rotation.profile_given,StageId.which_mode]
  cases s <;> simp only [Schedule.extra,Schedule.retries,Nat.zero_add] <;> rfl

private theorem rawSame {P Q : Profile D.p} (z : Initialized P D.table) (y : Initialized Q D.table)
    (h : P = Q) (s : Schedule) : D.specCore c P z s = D.specCore c Q y s := by
  cases h
  rfl

theorem rawEvaluate (j : StageId) (a w : List Bool) (e : w.length = (ExpLUTSaved.Uniform.select
    (D.target c) j).coinCount) :
    eval a (Assembler.decode (D.rawGenerator c (D.rawArgs c j))).gates w =
      (ExpLUTSaved.Uniform.select (D.target c) j).eval a w := by
  have v := Variable.exact_stage c.fits D.schedule.indexedParams (D.init c)
    (D.header c D.schedule) (D.schedule.query j)
  rw [D.rawAlign c,D.rawSame c (D.init c) c.initialized (D.input c).eq] at v
  exact v a w e

theorem rawMachine :
    ∃ (k : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM k Bool S) (b e : ℕ),
      let M := fun n => Machine.ofTM tm (b*(n+1)^e)
      (∀ n, (M n).Deterministic) ∧ (∀ n, (M n).descLen = (M 0).descLen) ∧
      PolyCost (fun n => (M n).cost) e ∧
      ∀ (j : StageId) (n : ℕ), (encTask (D.rawArgs c j)).length ≤ n →
        (M n).run (encTask (D.rawArgs c j)) = PMF.pure (D.rawGenerator c (D.rawArgs c j)) ∧
        ∀ y w, w.length = (ExpLUTSaved.Uniform.select (D.target c) j).coinCount →
          PMF.map (fun b => eval y (Assembler.decode b).gates w)
            ((M n).run (encTask (D.rawArgs c j))) =
              PMF.pure ((ExpLUTSaved.Uniform.select (D.target c) j).eval y w) := by
  obtain ⟨k,S,hS,tm,b,e,det,desc,cost,s⟩ := D.rawParametric c
  refine ⟨k,S,hS,tm,b,e,det,desc,cost,?_⟩
  intro j n l
  have t := s (D.rawArgs c j) n l
  refine ⟨t,?_⟩
  intro y w hw
  rw [t,PMF.pure_map]
  exact congrArg PMF.pure (D.rawEvaluate c j y w hw)
end Public

end ExpLUTSaved.Uniform
