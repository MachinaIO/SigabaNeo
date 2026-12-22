import PE.ExpLUT.Practical.CircuitUniformReplay

/-! Full stage replay for the configuration carried by Public. The public
tape has no precomputed instructions. It contains the root components,
two selectors and a unary iteration count. The other configuration fields
are specialized in the transition system. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Batch Param FinitePE SpectralSampler BlockSampler
namespace StageId

def mode : StageId → Mode
  | .setup => (false,false)
  | .keyGen => (false,true)
  | .enc => (true,false)
  | .dec => (true,true)

@[simp] theorem which_mode (j : StageId) : which (mode j) = j := by cases j <;> rfl
end StageId

namespace Schedule

def mode : Schedule → Mode
  | .classical _ => (false,false)
  | .indexed _ _ => (true,false)
  | .retry _ _ => (true,true)

def weights : Schedule → Vector (Fin (2^64)) 70
  | .classical u => u
  | _ => Vector.ofFn factors

def query (s : Schedule) (j : StageId) : Query := (j.mode,s.mode,s.extra+s.retries)

end Schedule

namespace Public
variable (D : Public) (c : D.Certificate)

def generator := Param.generate c.fits D.schedule.indexedParams (D.init c) D.schedule.weights

theorem generator_pt : MultiTapeTM.ComputableTidilyInPolyTime (D.generator c) encTask
    MultiTapeTM.encBits :=
  Param.generate_pt c.fits D.schedule.indexedParams (D.init c) D.schedule.weights

def args (j : StageId) := Param.input (Rotation.given (D.input c)) (D.schedule.query j)

theorem args_length (j : StageId) :
    (encTask (D.args c j)).length = 2*((D.p.n*D.p.n)*(2*(2*D.data.bits)))+
      (D.schedule.extra+D.schedule.retries)+19 := input_length _ _

theorem parametric :
    Timed encTask (D.generator c) := timed (D.generator_pt c)

private theorem align (s : Schedule) (j : StageId) :
    Param.target c.fits s.indexedParams (D.init c) s.weights
      (Rotation.given (D.input c)) (s.query j) =
      ExpLUTSaved.Uniform.select (D.specCore c (D.input c).profile (D.init c) s) j := by
  unfold Param.target Schedule.query
  simp only [Rotation.profile_given,StageId.which_mode]
  cases s <;> simp only [Schedule.extra,Schedule.retries,Nat.zero_add] <;> rfl

private theorem same {P Q : Profile D.p} (z : Initialized P D.table) (y : Initialized Q D.table)
    (h : P = Q) (s : Schedule) : D.specCore c P z s = D.specCore c Q y s := by
  cases h
  rfl

theorem evaluate (j : StageId) (a w : List Bool) (e : w.length = (ExpLUTSaved.Uniform.select
    (D.target c) j).coinCount) :
    eval a (Assembler.decode (D.generator c (D.args c j))).gates w =
      (ExpLUTSaved.Uniform.select (D.target c) j).eval a w := by
  have v := Param.exact_stage c.fits D.schedule.indexedParams (D.init c) D.schedule.weights
    (Rotation.given (D.input c)) (D.schedule.query j)
  rw [D.align c,D.same c (D.init c) c.initialized (D.input c).eq] at v
  exact v a w e

theorem machine :
    ∃ (k : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM k Bool S) (b e : ℕ),
      let M := fun n => Machine.ofTM tm (b*(n+1)^e)
      (∀ n, (M n).Deterministic) ∧ (∀ n, (M n).descLen = (M 0).descLen) ∧
      PolyCost (fun n => (M n).cost) e ∧
      ∀ (j : StageId) (n : ℕ), (encTask (D.args c j)).length ≤ n →
        (M n).run (encTask (D.args c j)) = PMF.pure (D.generator c (D.args c j)) ∧
        ∀ y w, w.length = (ExpLUTSaved.Uniform.select (D.target c) j).coinCount →
          PMF.map (fun b => eval y (Assembler.decode b).gates w)
            ((M n).run (encTask (D.args c j))) =
              PMF.pure ((ExpLUTSaved.Uniform.select (D.target c) j).eval y w) := by
  obtain ⟨k,S,hS,tm,b,e,det,desc,cost,s⟩ := D.parametric c
  refine ⟨k,S,hS,tm,b,e,det,desc,cost,?_⟩
  intro j n l
  have t := s (D.args c j) n l
  refine ⟨t,?_⟩
  intro y w hw
  rw [t,PMF.pure_map]
  exact congrArg PMF.pure (D.evaluate c j y w hw)
end Public

end ExpLUTSaved.Uniform
