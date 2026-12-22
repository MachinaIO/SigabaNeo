import VerifiedGate.Text
import PE.ExpLUT.Practical.IR.Accelerator

/-! End-to-end gate PTX comparison with the two-pass evaluation and sampler kernel interpretations. -/
namespace VerifiedGate
open Lachesis Lachesis.Front
open AdvancedEncryption.ExpLUT.Practical
open AdvancedEncryption.ExpLUT.Practical.FinitePE
open AdvancedEncryption.ExpLUT.Practical.Correctness
open AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler
open scoped ENNReal
open ExpLUTSaved.Uniform
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace Frontend
open CalendarTape
noncomputable section

variable {p : Params} {P : SpectralSampler.Profile p} {d : ℕ}
    (h : Fits p) (init : Initialized P factors)
    (data : ExpLUTSaved.Uniform.KeyNet.Matches (Tables.profileData p d) P)
    (mode : IR.Template) (shape : IR.Eval.Two p) (margin : Safe p)

include margin in
/-- Parse the checked-in graph, generate all four files, run the parsed
gate PTX and compare every stage with the lowered branch and sampler
programs. A wrong-length physical tape is a driver rejection. -/
theorem file_program (F : FinitePE.BP p) (x : Attr p) (b : Bool) (a : Address)
    (raw : ByteArray) (out : Option _root_.ExpLUT.Transcript) :
    let c := IR.configured h init mode.sampling
    let w := wiring h F x b
    let m := IR.Backend.core shape c
    let args := Listing.supply h init data mode.schedule
    let f := Listing.emit h init data mode.schedule
    IR.fromText h init data mode ExpLUTIR.source = some (args,f) ∧
    (FileDriver.process (fromText source a) (Listing.put f) w.inputs raw out ↔
      out = if raw.size*8 = m.tapeLength then
        some (Core.record (m.transcript w (Entropy.bits raw))) else none) := by
  have compiled := IR.source_ok h init data mode ExpLUTIR.source_supported
  refine ⟨compiled,?_⟩
  have eq := execution compiled margin F x b a raw out
  dsimp only at eq
  rw [eq,IR.Backend.reads shape _ ExpLUTIR.source_supported,
    IR.Backend.core_eq]
  rfl

include margin in
theorem file_law (u : Listing.Builder) {s k e : ℕ}
    (sizes : Entropy.Words (IR.Backend.core shape (IR.configured h init mode.sampling)) s k e) :
    FileDriver.Supports u h (Listing.supply h init data mode.schedule)
      (Listing.emit h init data mode.schedule)
      (IR.Backend.core shape (IR.configured h init mode.sampling)) := by
  apply FileDriver.supports _ sizes
  rw [IR.Backend.core_eq]
  exact (IR.source_ready h init data mode u margin
    (IR.source_ok h init data mode ExpLUTIR.source_supported)).2.2

theorem fast_program {n : ℕ} {g : Bool} (program : Correctness.Gates (Radix.select g n))
    (xx : Attr calendar) (msg : Bool) (a : Address)
    (order : Bus.Channel n → Device.Plan) (bus : Bus.Channel n)
    (guard : g = true ∨ ¬Call.excluded bus.view) :
    let c := IR.calendarFFT g n
    let w := wiring calendar_fits Block.date xx msg
    let tr := (IR.Accelerator.engine c).transcript w (Call.input bus.view)
    IR.sourceRun c ExpLUTIR.source w (Call.input bus.view) = some tr ∧
    tr = Bus.Channel.observe order g xx msg bus ∧
    ∀ out, Radix.onBytes (g:=g) (r:=n) program xx msg a bus.view out ↔
      out = some (Core.record tr) := by
  have h₀ := packed (g:=g) (n:=n) program (ExpLUTIR.canonical_iff.mpr rfl)
    xx msg a order bus guard
  dsimp only at h₀ ⊢
  refine ⟨IR.Accelerator.source_engine _ _ _ _,?_⟩
  rw [IR.run_eq _ (ExpLUTIR.canonical_iff.mpr rfl)] at h₀
  rw [IR.Accelerator.engine_eq]
  exact ⟨Option.some.inj h₀.1,h₀.2⟩

#print axioms file_program
#print axioms file_law
#print axioms fast_program
end
end Frontend

end VerifiedGate
