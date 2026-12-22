import PE.ExpLUT.Practical.Correctness.Compilation

/-! A file is accepted precisely when it is the canonical bit string of a dump. Every stage of the generator passes the check, including the linked KeyGen and Dec programs. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness.Listing
open SigabaNeo Cslib Cslib.Probability SigabaNeo.Lattices Compact PreimageSampling
open FinitePE BlockSampler CoinLoader ExpLUTSaved.Uniform
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
variable {p : Params}

open Batch Batch.Macro
set_option maxHeartbeats 300000

def Canonical (b : List Bool) := (Assembler.decode b).bits = b

def accepts (b : List Bool) := (Assembler.decode b).bits == b

theorem accepts_iff (b : List Bool) : accepts b = true ↔ ∃ d : Assembler.Dump, b = d.bits := by
  rw [accepts, beq_iff_eq]
  constructor
  · exact fun e => ⟨_,e.symm⟩
  · rintro ⟨d,rfl⟩
    rw [Assembler.decode_bits]

theorem packet_canonical (k : Batch.Kernel) (m n : ℕ) :
    Canonical (k.packet m n) := by
  rw [Canonical,Batch.packet_eq,Assembler.decode_bits]

theorem once_canonical (k : Batch.Kernel) (m n r : ℕ) :
    Canonical (codeword (once m n k,r)) := by
  rw [codeword]
  exact (once_compiled m n k r).symm ▸ packet_canonical k m n

variable (H : Fits p)

theorem linked {α : Type} {V : Depth.View p α} {T : Stage} {c : Batch.Call}
    (u : Depth.View.Uses H V T c) (t : ℕ) :
    Canonical ((Depth.View.scan H V).link T.coinCount t c) := by
  obtain ⟨k,_,q⟩ := u.body
  rw [u.input.trans (Depth.View.compressed_width H V)] at q
  rw [Depth.Scan.link_eq _ _ q]
  exact packet_canonical _ _ _

theorem serialized {J : ExpLUTSaved.Uniform.KeyNet.InputData p} {f : Factors} {k : ℕ}
    (z : Initialized J.profile f) (t : ℕ) (d : Calibrated.Request J k) (x : Query) :
    Canonical (Calibrated.generate H z k (Calibrated.input t d x)) := by
  rcases x with ⟨⟨_|_,_|_⟩,s,r⟩
  · simp only [Calibrated.input,Calibrated.generate,Variable.generate,Variable.request,
      Bool.false_eq_true,↓reduceIte]
    exact once_canonical _ _ _ _
  · rw [Calibrated.key_call]
    rcases s with ⟨_|_,_|_⟩
    · exact linked H (Calibrated.baseCall_ok H z d) t
    · exact linked H (Calibrated.baseCall_ok H z d) t
    · exact linked H (Calibrated.iCall_ok H z d r) t
    · exact linked H (Calibrated.rCall_ok H z d r) t
  · simp only [Calibrated.input,Calibrated.generate,Variable.generate,Variable.request,↓reduceIte]
    exact once_canonical _ _ _ _
  · exact linked H (Depth.Final.uses H) t

theorem job_canonical {J : ExpLUTSaved.Uniform.KeyNet.InputData p} {f : Factors} {k : ℕ}
    (z : Initialized J.profile f) (v : RationalTape.Job J k)
    (hv : RationalTape.Auto.Sized v) :
    Canonical (RationalTape.Auto.program H z v) := by
  rw [Wiring.output_eq H z v hv]
  exact serialized H z v.depth v.d v.query

variable {P : SpectralSampler.Profile p} {d : ℕ} (z : Initialized P factors)
    (a : ExpLUTSaved.Uniform.KeyNet.Matches (Tables.profileData p d) P)
    (mode : Mode)

theorem code_job (t : 0 < p.tMax) (j : StageId) :
    Tables.code H z a p.tMax mode j = RationalTape.Auto.program H
      (Tables.ready z a) (Tables.job z a t mode j) := by
  delta Tables.code RationalTape.Auto.program
  apply congrArg RationalTape.Auto.generate
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · exact (Tables.task_payload z a t (Tables.admits mode) j).symm

theorem canonical (j : StageId) : Canonical (emit H z a mode j) := by
  have t : 0 < p.tMax := H.alg.2.2.2.2.2.2.2.1
  have e := (congrFun (emit_eq H z a mode) j).trans
    ((Tables.run_eq H z a t mode j).trans (code_job H z a mode t j))
  exact (congrArg Canonical e).mpr
    (job_canonical H (Tables.ready z a) (Tables.job z a t mode j) (Tables.sized z a t mode j))

def validFiles (f : Files) :=
  accepts (f .setup) && accepts (f .keyGen) && accepts (f .enc) && accepts (f .dec)

theorem validFiles_iff (f : Files) :
    validFiles f = true ↔ ∀ j, Canonical (f j) := by
  simp only [validFiles,accepts,Bool.and_eq_true,beq_iff_eq,Canonical]
  constructor
  · rintro ⟨⟨⟨a,b⟩,c⟩,d⟩ j
    cases j <;> assumption
  · exact fun g => ⟨⟨⟨g _,g _⟩,g _⟩,g _⟩

theorem emitted : validFiles (emit H z a mode) = true :=
  (validFiles_iff _).mpr (canonical H z a mode)

#print axioms accepts_iff
#print axioms emitted

end AdvancedEncryption.ExpLUT.Practical.Correctness.Listing
