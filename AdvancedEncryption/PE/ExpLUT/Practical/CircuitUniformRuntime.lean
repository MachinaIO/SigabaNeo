import PE.ExpLUT.Practical.CircuitUniformPolicy

/-! One deterministic interpreter for all public descriptions. Two
interfaces are related by an exact simulation. In the first, the
architecture is on tape. In the second, the same prefix is installed
in paid finite control, leaving just the public fields on tape. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Portable
open Turing.MultiTapeTM
open BlockSampler FinitePE
open ExpLUTSaved.Uniform.KeyNet (InputData)
open Calibrated (encTask input Request)

structure Runtime where
  device : Device
  factor : ℕ
  degree : ℕ
  limit : ℕ
  power : ℕ
  valid : RegisterCompiler device.model factor degree limit power

theorem runtime_exists : Nonempty Runtime := by
  obtain ⟨d,c,e,u,v,h⟩ := Device.obtain_device effective
  exact ⟨d,c,e,u,v,h⟩

namespace Runtime
variable (R : Runtime)

def universal (n : ℕ) : Machine := R.device.machine (R.factor*(n+1)^R.degree)
def installed (s : Shape) (n : ℕ) : Machine :=
  R.device.staged (Virtual.data encShape s) R.factor R.degree n

theorem onTape (a : Source) (n : ℕ) (l : (encSource a).length ≤ n) :
    (R.universal n).run (encSource a) = PMF.pure (compile a) := by
  let f := (Virtual.data encShape a.1).length
  have hp : (encSource a).length = f+(encTask a.2).length := List.length_append
  have h := R.valid.exact_run a.1 a.2 (n-f) (by omega)
  rw [Virtual.staged,Virtual.law,←Device.ofTM,Virtual.clock,show
      (Virtual.data encShape a.1).length+(n-f) = n by change f+(n-f) = n; omega] at h
  exact h

theorem same (s : Shape) (x : Calibrated.Task) (n : ℕ) :
    (R.installed s n).run (encTask x) =
      (R.universal ((Virtual.data encShape s).length+n)).run (encSource (s,x)) :=
  R.device.specialize_run _ _ _

theorem onBoard (s : Shape) (x : Calibrated.Task) (n : ℕ) (l : (encTask x).length ≤ n) :
    (R.installed s n).run (encTask x) = PMF.pure (applyShape s x) := by
  rw [same]
  exact R.onTape (s,x) _ (by rw [encSource,encPair_apply,List.length_append]; exact Nat.add_le_add_left l _)

theorem deterministic (n : ℕ) : (R.universal n).Deterministic := Device.deterministic _ _

theorem clock (n : ℕ) : (R.universal n).time = R.factor*(n+1)^R.degree := rfl

theorem description (n : ℕ) :
    (R.universal n).descLen =
      6*R.device.states*3^R.device.tapes*(4+4*R.device.tapes+R.device.states.size) := by
  rw [Machine.descLen]
  change 6*R.device.states*3^R.device.tapes*3^0*Machine.entryBits R.device.tapes R.device.states 0 = _
  simp [Machine.entryBits]

theorem fees {N : ℕ → ℕ} {g : ℕ} (l : PolyCost N g) :
    PolyCost (fun i => (R.universal (N i)).cost) (g*R.degree) := by
  have a := (l.add (PolyCost.const 1)).weaken (b := g) (by simp)
  have b := (PolyCost.const R.factor).mul (a.pow R.degree)
  exact (b.add (PolyCost.const (R.universal 0).descLen)).weaken (by simp)

end Runtime
end Portable
end ExpLUTSaved.Uniform
