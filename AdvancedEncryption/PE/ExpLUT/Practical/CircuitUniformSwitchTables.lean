import PE.ExpLUT.Practical.CircuitUniformSwitchPublic

/-! Project convention for rational table generation. The actual
controller does not depend on the stage, depth, retry count or query.
It is built for one width and public capacity. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Tables
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

open Turing.MultiTapeTM
open Wiring (Tick Script Field get getCode send right left mark mark_read)
variable {i j n r m t k u : ℕ} {x y z o : List Bool}

open Batch Turing.MultiTapeTM
open ExpLUTSaved.Uniform.KeyNet (InputData Matches)
open BlockSampler SpectralSampler PreimageSampling FinitePE
open RationalTape (Job)
open Switch (Builder Front)
variable {p : Params} {P : Profile p} {d t : ℕ}
  (h : Fits p) (z : Initialized P factors) (a : Matches (profileData p d) P)

def panel (s : Schedule) := Switch.board h (ready z a) (span s)
def controller (s : Schedule) (n : ℕ) := Switch.generator (panel h z a s) n
def instructions (t : ℕ) (s : Schedule) (j : StageId) :=
  Switch.command (request z a (admits s)) t (s.query j)

theorem controlled (ht : 0 < t) (s : Schedule) (j : StageId)
    (l : t ≤ n) (r : s.extra+s.retries ≤ n) :
    Result (fun _ => controller h z a s n) (instructions z a t s j)
      (code h z a t s j) (select (protocol h z ht s) j) := by
  have v := Switch.registers h (ready z a) (job z a ht s j).d (Depth.resize h ht)
    (s.query j) l r
  have u : Result (fun _ => controller h z a s n) (instructions z a t s j)
      (RationalTape.Auto.program h (ready z a) (job z a ht s j)) ((job z a ht s j).target h) := by
    rw [Wiring.output_eq h (ready z a) (job z a ht s j) (sized z a ht s j)]
    exact v
  rw [job,destination] at u
  exact u

theorem controlled_stage (s : Schedule)
    (l : p.tMax ≤ n) (r : s.extra+s.retries ≤ n) (j : StageId) :
    Result (fun _ => controller h z a s n) (instructions z a p.tMax s j)
      (code h z a p.tMax s j) (select (wanted h z s) j) := by
  have u := controlled h z a h.alg.2.2.2.2.2.2.2.1 s j l r
  rwa [protocol_eq] at u

theorem generated_run (A : Builder) (D : Front) (ht : 0 < t) (s : Schedule)
    (l : t ≤ n) (r : s.extra+s.retries ≤ n) (j : StageId) :
    let B := panel h z a s
    let x := tape p d t s j
    let f := (D.machine x.length).run x
    let g := (Switch.builderAt B n A).run (Switch.encSource (B,n))
    PMF.map Switch.load g = PMF.pure (controller h z a s n) ∧
    f = PMF.pure (instructions z a t s j) ∧
    f.bind (fun w => g.bind (fun u => (Switch.load u).run w)) = PMF.pure (code h z a t s j) ∧
    Result (fun _ => controller h z a s n) (instructions z a t s j)
      (code h z a t s j) (select (protocol h z ht s) j) := by
  have v := Switch.combined h (ready z a) A D (job z a ht s j) (sized z a ht s j) l r
  exact ⟨A.produces _ _,Front.tape h D (job z a ht s j) (sized z a ht s j),
    v.1,controlled h z a ht s j l r⟩

end ExpLUTSaved.Uniform.Tables
