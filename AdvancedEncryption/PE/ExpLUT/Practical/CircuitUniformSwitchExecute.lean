import PE.ExpLUT.Practical.CircuitUniformCached

/-! Direct generation using only integer operations after extracting
the rational numerators and denominators. The loaded finite controller
checks the mode and both counts and emits the program. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Tables
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

variable {n k : ℕ}
open Batch Turing.MultiTapeTM
open ExpLUTSaved.Uniform.KeyNet (InputData Matches)
open BlockSampler SpectralSampler PreimageSampling FinitePE
open RationalTape (Job)
open Switch (Builder Front)
variable {p : Params} {P : Profile p} {d t : ℕ}
  (h : Fits p) (z : Initialized P factors) (a : Matches (profileData p d) P)

def binary (k n : ℕ) := Switch.build (Switch.board h (ready z a) k,n)

def execute (k n t : ℕ) (s : Schedule) (j : StageId) :=
  Switch.eval (binary h z a k n) (Cached.prepare (RationalTape.describe p (baseData a).data.bits k) (Cached.payload p d t s j))

theorem execute_eq (s : Schedule) (y : Admits k s)
    (ht : 0 < t) (l : t ≤ n) (r : s.extra+s.retries ≤ n) (j : StageId) :
    execute h z a k n t s j = answer h z a k t s j := by
  have u : Cached.prepare (RationalTape.describe p (baseData a).data.bits k)
      (payload p d t s j) = header z a y t j :=
    (Cached.prepare_eq _ _).trans (preprocess z a s y ht j)
  rw [execute,binary,Switch.compiled_ok,Cached.payload_eq,u]
  exact Device.computes _ ((shared_run h z a s y ht l r j).build _ le_rfl)

theorem execute_stage (s : Schedule) (y : Admits k s)
    (l : p.tMax ≤ n) (r : s.extra+s.retries ≤ n) (j : StageId) :
    let B := execute h z a k n p.tMax s j
    Result (fun _ => Switch.load (binary h z a k n)) (header z a y p.tMax j)
      B (select (wanted h z s) j) := by
  dsimp only
  rw [execute_eq h z a s y h.alg.2.2.2.2.2.2.2.1 l r,binary,Switch.load_ok]
  exact shared_stage h z a s y l r j

def run (t : ℕ) (s : Schedule) (j : StageId) :=
  let n := max t (s.extra+s.retries)
  let f := Cached.front (RationalTape.Auto.draft p (24*2^48),Cached.payload p d t s j)
  Switch.eval (binary h z a (span s) n) f

theorem run_eq (ht : 0 < t) (s : Schedule) (j : StageId) :
    run h z a t s j = code h z a t s j := by
  have e := controlled h z a ht s j (le_max_left t (s.extra+s.retries)) (le_max_right _ _)
  have u : Switch.render (RationalTape.Auto.draft p (24*2^48),payload p d t s j) =
      instructions z a t s j :=
    Switch.ready h (job z a ht s j) (sized z a ht s j)
  rw [run,Cached.payload_eq,Cached.front_eq,u,binary,Switch.compiled_ok]
  exact Device.computes _ (e.build _ le_rfl)

theorem actual (s : Schedule) (j : StageId) :
    let n := max p.tMax (s.extra+s.retries)
    let B := run h z a p.tMax s j
    Result (fun _ => controller h z a s n) (instructions z a p.tMax s j) B
      (select (wanted h z s) j) := by
  dsimp only
  rw [run_eq h z a h.alg.2.2.2.2.2.2.2.1]
  exact controlled_stage h z a s (le_max_left _ _) (le_max_right _ _) j

end ExpLUTSaved.Uniform.Tables
