import PE.ExpLUT.Practical.CircuitUniformSwitchGrowth

/-! The rational front end has no circuit or board input. It computes
the public tape read by the concrete controller, including both unary
counts, from a numeric description alone. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Switch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

open Turing.MultiTapeTM
open Wiring (Tick Script Field get getCode send right left mark mark_read)
variable {i j n r m t k u : ℕ} {x y z o : List Bool}

open Batch (Query Mode encMode)
open Portable (Shape encShape)
open Wiring (script count pins)
open FinitePE BlockSampler

open RationalTape (Job)
open RationalTape.Auto (Input encInput request Sized)
open ComputableTidilyInPolyTime

def prepare (x : Calibrated.Task) := word x.2.2.2.2 x.1 (Wiring.fields x)
def render (x : Input) := prepare (RationalTape.Auto.registers x)

theorem prepare_pt : ComputableTidilyInPolyTime prepare Calibrated.encTask encBits := by
  have a := fst encUnary Variable.encTask
  have b := (snd encUnary Variable.encTask).snd'.snd'.snd'
  exact bitsCons b.fst'.fst' (bitsCons b.fst'.snd'
    (bitsCons b.snd'.fst'.fst' (bitsCons b.snd'.fst'.snd'
    (bitsAppend ((bitsReplicate true).comp a) (bitsCons (const false)
      (bitsAppend ((bitsReplicate true).comp b.snd'.snd') (bitsCons (const false) Wiring.fields_pt)))))))

theorem render_pt : ComputableTidilyInPolyTime render encInput encBits :=
  prepare_pt.comp RationalTape.Auto.registers_pt

variable {p : Params} {J : KeyNet.InputData p} {f : Factors}
  (h : Fits p) (b : Initialized J.profile f)

include h in
theorem ready (x : Job J k) (l : Sized x) :
    render (request x) = command x.d x.depth x.query := by
  have e : RationalTape.Auto.layout (RationalTape.Auto.draft p J.data.seedCut)
      (RationalTape.constants x.gadget x.rounding x.turns x.d.spec.a) =
      RationalTape.describe p J.data.bits k := by
    rw [RationalTape.Auto.layout_eq h,←x.agree,←l.data,←l.step]
  have v : RationalTape.Auto.registers (request x) = Calibrated.input x.depth x.d x.query := by
    change RationalTape.expand
      (RationalTape.Auto.layout (RationalTape.Auto.draft p J.data.seedCut)
        (RationalTape.constants x.gadget x.rounding x.turns x.d.spec.a)) _ = _
    rw [e]
    exact RationalTape.expand_eq x.d x.agree x.query
  rw [render,v]
  rfl

structure Front where
  device : Device
  c : ℕ
  e : ℕ
  run : ∀ x n, (encInput x).length ≤ n →
    (device.machine (c*(n+1)^e)).run (encInput x) = PMF.pure (render x)

theorem arithmetic : Nonempty Front := by
  obtain ⟨k,S,fin,t,c,e,_,_,_,v⟩ := Batch.timed render_pt
  let i := Finite.equivFin S
  refine ⟨Device.pack i t.q₀ t.tr,c,e,?_⟩
  intro x n l
  rw [Device.pack_run,Device.normalize]
  exact v x n l

namespace Front
variable (A : Front)
def machine (n : ℕ) := A.device.machine (A.c*(n+1)^A.e)
theorem deterministic (n : ℕ) : (A.machine n).Deterministic := Device.deterministic _ _
theorem constant (n : ℕ) : (A.machine n).descLen = (A.machine 0).descLen := rfl
theorem clock (n : ℕ) : (A.machine n).time = A.c*(n+1)^A.e := rfl

theorem cost {N : ℕ → ℕ} {g : ℕ} (v : PolyCost N g) :
    PolyCost (fun i => (A.machine (N i)).cost) (g*A.e) := by
  have a := (v.add (PolyCost.const 1)).weaken (b := g) (by simp)
  have b := (PolyCost.const A.c).mul (a.pow A.e)
  exact (b.add (PolyCost.const (A.machine 0).descLen)).weaken (by simp)

include h in
theorem tape (x : Job J k) (l : Sized x) :
    let v := RationalTape.Auto.publicWord x
    (A.machine v.length).run v = PMF.pure (command x.d x.depth x.query) := by
  rw [←ready h x l]
  exact A.run _ _ le_rfl

end Front

end ExpLUTSaved.Uniform.Switch
