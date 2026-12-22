import PE.ExpLUT.Practical.CircuitUniformDriver

/-! From rational public data and a schedule directly to serialized programs.
The scheduler width is inferred, including for arbitrary step and cutoff.
All mathematical profile inputs are erased. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Tables
open Batch Turing.MultiTapeTM
open ExpLUTSaved.Uniform.KeyNet (InputData Matches)
open BlockSampler SpectralSampler PreimageSampling FinitePE
open RationalTape (Job)
open RationalTape.Auto (Driver)
variable {p : Params} {P : Profile p} {d t : ℕ}
  (h : Fits p) (z : Initialized P factors) (a : Matches (profileData p d) P)
  (D : Driver)

def span (s : Schedule) := max s.indexedParams.step.size s.indexedParams.cutoff.size

theorem admits (s : Schedule) : Admits (span s) s := by
  have n : span s ≤ Adjustable.len (span s) := Nat.le_add_left _ _
  exact ⟨(Nat.size_le.mp le_rfl).trans_le (Nat.pow_le_pow_right (by decide) ((le_max_left _ _).trans n)),
         (Nat.size_le.mp le_rfl).trans_le (Nat.pow_le_pow_right (by decide) ((le_max_right _ _).trans n))⟩

def job (ht : 0 < t) (s : Schedule) (j : StageId) :=
  task z a ht (admits s) j

theorem sized (ht : 0 < t) (s : Schedule) (j : StageId) :
    RationalTape.Auto.Sized (job z a ht s j) := ⟨rfl,rfl⟩

def tape (p : Params) (d t : ℕ) (s : Schedule) (j : StageId) :=
  RationalTape.Auto.encInput (RationalTape.Auto.draft p (24 * 2^48), payload p d t s j)

def code (t : ℕ) (s : Schedule) (j : StageId) :=
  RationalTape.Auto.generate (Portable.shape h (ready z a) (span s),
    RationalTape.Auto.draft p (24 * 2^48),payload p d t s j)

def maker (s : Schedule) : ℕ → Machine := D.generator h (ready z a) (span s)

theorem auto (ht : 0 < t) (s : Schedule) (j : StageId) :
    Result (maker h z a D s) (tape p d t s j) (code h z a t s j)
      (select (protocol h z ht s) j) := by
  have e := D.exact h (ready z a) (job z a ht s j) (sized z a ht s j)
  rw [job,destination] at e
  exact e

theorem auto_stage (s : Schedule) (j : StageId) :
    Result (maker h z a D s) (tape p d p.tMax s j) (code h z a p.tMax s j)
      (select (wanted h z s) j) := by
  have e := auto h z a D h.alg.2.2.2.2.2.2.2.1 s j
  rwa [protocol_eq] at e

theorem auto_original (j : StageId) :
    Result (maker h z a D classical) (tape p d p.tMax classical j)
      (code h z a p.tMax classical j)
      (select (FinitePE.core h P factors (generated P factors z)) j) := by
  have r := auto_stage h z a D classical j
  have k : (fun i : Fin 70 => (Vector.ofFn factors)[i]) = factors := by
    funext i
    exact Vector.getElem_ofFn i.isLt
  have e : wanted h z classical = FinitePE.core h P factors (generated P factors z) := by
    unfold classical
    rw [wanted,k]
  rwa [e] at r

end Tables
end ExpLUTSaved.Uniform
