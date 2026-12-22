import PE.ExpLUT.Practical.CircuitUniformCoins
import PE.ExpLUT.Practical.CircuitUniformRawInstances

/-! From the concrete public description to depth machine arguments. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Batch Variable FinitePE SpectralSampler BlockSampler
open Param (Rotation)
namespace Public
variable (D : Public) (c : D.Certificate)

def depthGenerator := Depth.generate c.fits D.schedule.indexedParams (D.init c)

theorem depthGenerator_pt : MultiTapeTM.ComputableTidilyInPolyTime (D.depthGenerator c) Depth.encTask
    MultiTapeTM.encBits :=
  Depth.generate_pt c.fits D.schedule.indexedParams (D.init c)

def depthArgs (j : StageId) := Depth.input D.p.tMax (D.header c D.schedule) (D.schedule.query j)

theorem depthArgs_length (j : StageId) :
    (Depth.encTask (D.depthArgs c j)).length = 2*D.p.tMax+1+(2*((D.p.n*D.p.n)*(2*(2*D.data.bits)))+2*(70*64)+2*(70*64)+
      (D.schedule.extra+D.schedule.retries)+21) := Depth.input_length _ _

theorem depthParametric :
    Timed Depth.encTask (D.depthGenerator c) := timed (D.depthGenerator_pt c)

private theorem depthAlign (s : Schedule) (j : StageId) :
    Depth.target (p := D.p) (t := D.p.tMax) c.fits s.indexedParams (D.header c s) (s.query j) =
      ExpLUTSaved.Uniform.select (D.specCore c (D.input c).profile (D.init c) s) j := by
  change Variable.target c.fits s.indexedParams (D.header c s) (s.query j) = _
  unfold Variable.target Schedule.query header
  simp only [Rotation.profile_given,StageId.which_mode]
  cases s <;> simp only [Schedule.extra,Schedule.retries,Nat.zero_add] <;> rfl

private theorem depthSame {P Q : Profile D.p} (z : Initialized P D.table) (y : Initialized Q D.table)
    (h : P = Q) (s : Schedule) : D.specCore c P z s = D.specCore c Q y s := by
  cases h
  rfl

theorem depthEvaluate (j : StageId) (a w : List Bool) (e : w.length = (ExpLUTSaved.Uniform.select
    (D.target c) j).coinCount) :
    eval a (Assembler.decode (D.depthGenerator c (D.depthArgs c j))).gates w =
      (ExpLUTSaved.Uniform.select (D.target c) j).eval a w := by
  have v := Depth.replay (t := D.p.tMax) c.fits D.schedule.indexedParams (D.init c) c.fits
    (D.header c D.schedule) (D.schedule.query j)
  rw [D.depthAlign c,D.depthSame c (D.init c) c.initialized (D.input c).eq] at v
  exact v a w e

theorem depthImplements (j : StageId) :
    Assembler.Implements (D.depthGenerator c (D.depthArgs c j))
      (ExpLUTSaved.Uniform.select (D.target c) j) := by
  have v := Depth.implements (t := D.p.tMax) c.fits D.schedule.indexedParams (D.init c) c.fits
    (D.header c D.schedule) (D.schedule.query j)
  rw [D.depthAlign c,D.depthSame c (D.init c) c.initialized (D.input c).eq] at v
  exact v

theorem depthMachine :
    ∃ (k : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM k Bool S) (b e : ℕ),
      let M := fun n => Machine.ofTM tm (b*(n+1)^e)
      (∀ n, (M n).Deterministic) ∧ (∀ n, (M n).descLen = (M 0).descLen) ∧
      PolyCost (fun n => (M n).cost) e ∧
      ∀ (j : StageId) (n : ℕ), (Depth.encTask (D.depthArgs c j)).length ≤ n →
        (M n).run (Depth.encTask (D.depthArgs c j)) = PMF.pure (D.depthGenerator c (D.depthArgs c j)) ∧
        ∀ y w, w.length = (ExpLUTSaved.Uniform.select (D.target c) j).coinCount →
          PMF.map (fun b => eval y (Assembler.decode b).gates w)
            ((M n).run (Depth.encTask (D.depthArgs c j))) =
              PMF.pure ((ExpLUTSaved.Uniform.select (D.target c) j).eval y w) := by
  obtain ⟨k,S,hS,tm,b,e,det,desc,cost,s⟩ := D.depthParametric c
  refine ⟨k,S,hS,tm,b,e,det,desc,cost,?_⟩
  intro j n l
  have t := s (D.depthArgs c j) n l
  refine ⟨t,?_⟩
  intro y w hw
  rw [t,PMF.pure_map]
  exact congrArg PMF.pure (D.depthEvaluate c j y w hw)
end Public

end ExpLUTSaved.Uniform
