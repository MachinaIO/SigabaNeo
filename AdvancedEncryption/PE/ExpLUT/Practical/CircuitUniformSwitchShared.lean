import PE.ExpLUT.Practical.CircuitUniformSwitchFixed

/-! Specializations to the exact project core and retry variants.
Each controller is shared by all four stages. The raw transfer theorem
is Tables.generated_run. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Tables
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

variable {n : ℕ}
open Batch Turing.MultiTapeTM
open ExpLUTSaved.Uniform.KeyNet (InputData Matches)
open BlockSampler SpectralSampler PreimageSampling FinitePE
open RationalTape (Job)
open Switch (Builder Front)
variable {p : Params} {P : Profile p} {d t : ℕ}
  (h : Fits p) (z : Initialized P factors) (a : Matches (profileData p d) P)

theorem classical_control (l : p.tMax ≤ n) (j : StageId) :
    Result (fun _ => controller h z a classical n) (instructions z a p.tMax classical j)
      (code h z a p.tMax classical j)
      (select (FinitePE.core h P factors (generated P factors z)) j) := by
  have q := controlled_stage h z a classical l (Nat.zero_le _) j
  have r := classical_stage h z a j
  exact ⟨q.deterministic,q.build,r.correct,r.replay⟩

def shared (k n : ℕ) := Switch.generator (Switch.board h (ready z a) k) n
def header {k : ℕ} {s : Schedule} (y : Admits k s) (t : ℕ) (j : StageId) :=
  Switch.command (request z a y) t (s.query j)

theorem shared_run {k : ℕ} (s : Schedule) (y : Admits k s)
    (ht : 0 < t) (l : t ≤ n) (r : s.extra+s.retries ≤ n) (j : StageId) :
    Result (fun _ => shared h z a k n) (header z a y t j)
      (answer h z a k t s j) (select (protocol h z ht s) j) := by
  have v := Switch.registers h (ready z a) (request z a y) (Depth.resize h ht) (s.query j) l r
  have w : Result (fun _ => shared h z a k n) (header z a y t j)
      ((task z a ht y j).image h (ready z a)) ((task z a ht y j).target h) := by
    rw [Job.image,RationalTape.generate,Function.comp_apply,Job.args,
      RationalTape.expand_eq _ (task z a ht y j).agree]
    exact v
  rw [destination] at w
  exact w

theorem shared_stage {k : ℕ} (s : Schedule) (y : Admits k s)
    (l : p.tMax ≤ n) (r : s.extra+s.retries ≤ n) (j : StageId) :
    Result (fun _ => shared h z a k n) (header z a y p.tMax j)
      (answer h z a k p.tMax s j) (select (wanted h z s) j) := by
  have v := shared_run h z a s y h.alg.2.2.2.2.2.2.2.1 l r j
  rwa [protocol_eq] at v

theorem shared_classical (l : p.tMax ≤ n) (j : StageId) :
    Result (fun _ => shared h z a 0 n) (header z a baseline p.tMax j)
      (answer h z a 0 p.tMax classical j)
      (select (FinitePE.core h P factors (generated P factors z)) j) := by
  have v := shared_stage h z a classical baseline l (Nat.zero_le _) j
  have e : wanted h z classical = FinitePE.core h P factors (generated P factors z) := by
    have k : (fun i : Fin 70 => (Vector.ofFn factors)[i]) = factors := by
      funext i
      exact Vector.getElem_ofFn i.isLt
    unfold classical
    rw [wanted,k]
  rwa [e] at v

def fixedTape (k : ℕ) (x : RationalTape.Work) :=
  Switch.prepare (RationalTape.expand (RationalTape.describe p (baseData a).data.bits k) x)

theorem preprocessor (k : ℕ) :
    Batch.Timed RationalTape.encWork (fixedTape a k) :=
  Batch.timed (Switch.prepare_pt.comp (RationalTape.expand_pt _))

theorem preprocess {k : ℕ} (s : Schedule) (y : Admits k s)
    (ht : 0 < t) (j : StageId) :
    fixedTape a k (payload p d t s j) = header z a y t j := by
  have u := RationalTape.expand_eq (t := t) (request z a y) (task z a ht y j).agree (s.query j)
  unfold fixedTape
  exact congrArg Switch.prepare u

end ExpLUTSaved.Uniform.Tables
