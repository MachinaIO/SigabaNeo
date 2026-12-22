import PE.ExpLUT.Practical.IR.Text
import PE.ExpLUT.Practical.IR.Compiler

/-! Executable entry point from assembly text to four gate programs. Unknown opcodes, bad shapes and unsupported rewrites are refused. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open SigabaNeo Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler
open FinitePE Correctness ExpLUTSaved.Uniform
open ExpLUTIR (parseText supported emitText exportProgram readText)
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {p : Params} {P : SpectralSampler.Profile p} {d : ℕ} (H : Fits p)
    (z : Initialized P factors)
    (a : ExpLUTSaved.Uniform.KeyNet.Matches (Tables.profileData p d) P)
    (mode : Template)

/-- The same parsed bundle is input to the interpreter and to code generation. -/
@[macro_inline] def fromText (src : String) :=
  (parseText src).bind fun x => compile H z a mode x

theorem source_ok {src : String} (h : supported src) :
    fromText H z a mode src =
      some (Listing.supply H z a mode.schedule,Listing.emit H z a mode.schedule) := by
  rw [fromText,(ExpLUTIR.supports_iff _).mp h,Option.bind_some]
  exact accepted _ _ _ _ (ExpLUTIR.canonical_iff.mpr rfl)

theorem source_rejected (src : String) :
    fromText H z a mode src = none ↔ ¬ supported src := by
  rw [fromText,ExpLUTIR.supports_iff]
  cases parseText src <;> simp [refused]

noncomputable def sourceRun (c : Config p) (src : String) (w : Core.Wiring) (t : List Bool) :=
  (parseText src).bind fun x => run c x w t

theorem source_exact (c : Config p) {src : String} (h : supported src)
    (w : Core.Wiring) (t : List Bool) :
    sourceRun c src w t = some ((machine c).transcript w t) := by
  rw [sourceRun,(ExpLUTIR.supports_iff _).mp h,Option.bind_some]
  exact run_eq _ (ExpLUTIR.canonical_iff.mpr rfl) _ _

theorem source_ready (u : Listing.Builder) (m : Safe p) {src : String} {args files : Listing.Files}
    (ok : fromText H z a mode src = some (args,files)) :
    supported src ∧ readText src = some ExpLUTIR.program ∧
    Listing.Ready u H args files (machine (configured H z mode.sampling)) := by
  obtain ⟨b,he,hc⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨pass,_,ready⟩ := installed H z a mode u m hc
  have hs : supported src := by
    rw [ExpLUTIR.supports_iff,he,ExpLUTIR.canonical_iff.mp pass]
  exact ⟨hs,ExpLUTIR.recognized hs,ready⟩

theorem canonical_source :
    fromText H z a mode (emitText exportProgram) =
      some (Listing.supply H z a mode.schedule,Listing.emit H z a mode.schedule) :=
  source_ok _ _ _ _ ((ExpLUTIR.supports_iff _).mpr (ExpLUTIR.roundtrip _))

end AdvancedEncryption.ExpLUT.Practical.IR
