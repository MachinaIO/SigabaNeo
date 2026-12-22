import PE.ExpLUT.Practical.CircuitUniformSwitchExecute

/-! A closed-program API. The only Prop inputs assert the source
profile laws. The numeric input, the intermediate controller and the
final serialized gate list are all executable definitions. -/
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

def numeric (p : Params) (d t : ℕ) (s : Schedule) (j : StageId) :=
  (RationalTape.Auto.draft p (24*2^48),Cached.payload p d t s j)

def publicBits (p : Params) (d t : ℕ) (s : Schedule) (j : StageId) :=
  Cached.front (numeric p d t s j)

def capacity (t : ℕ) (s : Schedule) := max t (s.extra+s.retries)

def image (t : ℕ) (s : Schedule) := binary h z a (span s) (capacity t s)

def loaded (t : ℕ) (s : Schedule) := Switch.load (image h z a t s)

theorem loaded_eq (t : ℕ) (s : Schedule) :
    loaded h z a t s = controller h z a s (capacity t s) :=
  Switch.load_ok _ _

include h in
theorem numeric_eq (ht : 0 < t) (s : Schedule) (j : StageId) :
    publicBits p d t s j = instructions z a t s j := by
  rw [publicBits,Cached.front_eq,numeric,Cached.payload_eq]
  exact Switch.ready h (job z a ht s j) (sized z a ht s j)

theorem concrete (ht : 0 < t) (s : Schedule) (j : StageId) :
    let M := loaded h z a t s
    let x := publicBits p d t s j
    let Y := run h z a t s j
    Result (fun _ => M) x Y (select (protocol h z ht s) j) := by
  dsimp only
  rw [loaded_eq,numeric_eq h z a ht,run_eq h z a ht]
  exact controlled h z a ht s j (le_max_left _ _) (le_max_right _ _)

theorem concrete_stage (s : Schedule) (j : StageId) :
    Result (fun _ => loaded h z a p.tMax s) (publicBits p d p.tMax s j)
      (run h z a p.tMax s j) (select (wanted h z s) j) := by
  have v := concrete h z a h.alg.2.2.2.2.2.2.2.1 s j
  dsimp only at v
  rwa [protocol_eq] at v

theorem classical_program (j : StageId) :
    Result (fun _ => loaded h z a p.tMax Cached.classical) (publicBits p d p.tMax Cached.classical j)
      (run h z a p.tMax Cached.classical j)
      (select (FinitePE.core h P factors (generated P factors z)) j) := by
  rw [Cached.classical_eq]
  have u := concrete_stage h z a classical j
  have v := classical_stage h z a j
  rw [←run_eq h z a h.alg.2.2.2.2.2.2.2.1] at v
  exact ⟨u.deterministic,u.build,v.correct,v.replay⟩

theorem halted (ht : 0 < t) (s : Schedule) (j : StageId) :
    let u := image h z a t s
    let c := Switch.play (Switch.scan u.length u) (publicBits p d t s j)
    c.state = none ∧ c.output = run h z a t s j := by
  refine ⟨?_,rfl⟩
  let b := Switch.board h (ready z a) (span s)
  have v := Switch.valid b (s.query j) (t := t) (n := capacity t s)
    (le_max_left _ _) (le_max_right _ _) (Wiring.pin_length (request z a (admits s)) (s.query j))
  rw [numeric_eq h z a ht,image,binary,Switch.build]
  dsimp only
  rw [Switch.scan_ok _ le_rfl]
  exact v.complete.1

end ExpLUTSaved.Uniform.Tables
