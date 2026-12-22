import VerifiedGate.IR
import PE.ExpLUT.Practical.IR.Source

/-! Parse the actual IR text before generating the files used by the verified gate PTX backend. -/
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
    {h : Fits p} {init : Initialized P factors}
    {data : ExpLUTSaved.Uniform.KeyNet.Matches (Tables.profileData p d) P}
    {mode : IR.Template} {src : String} {args files : Listing.Files}
    (compiled : IR.fromText h init data mode src = some (args,files)) (margin : Safe p)
    (F : FinitePE.BP p) (x : Attr p) (b : Bool) (loc : Address)
include compiled margin

theorem execution (raw : ByteArray) (out : Option _root_.ExpLUT.Transcript) :
    let c := IR.configured h init mode.sampling
    let w := wiring h F x b
    FileDriver.process (fromText source loc) (Listing.put files) w.inputs raw out ↔
    out = if raw.size * 8 = (IR.machine c).tapeLength then
      (IR.sourceRun c src w (Entropy.bits raw)).map Core.record else none := by
  obtain ⟨g,he,ok⟩ := Option.bind_eq_some_iff.mp compiled
  dsimp only
  rw [path ok margin F x b loc,IR.sourceRun,he,Option.bind_some,expected]

theorem distribution (u : Listing.Builder) {s k e : ℕ}
    (sizes : Entropy.Words (IR.machine (IR.configured h init mode.sampling)) s k e)
    (run : Listing.Files → ByteArray → Option _root_.ExpLUT.Transcript)
    (runs : ∀ raw, FileDriver.process (fromText source loc) (Listing.put files)
      (wiring h F x b).inputs raw (run files raw)) :
    let c := IR.configured h init mode.sampling
    let w := wiring h F x b
    FileDriver.experiment u args ((s+k+e)*8) run =
      (BitString.uniformList (IR.machine c).tapeLength).map
        (fun t => (IR.sourceRun c src w t).map Core.record) := by
  obtain ⟨g,he,ok⟩ := Option.bind_eq_some_iff.mp compiled
  dsimp only
  rw [law ok margin F x b loc u sizes run runs]
  simp only [IR.sourceRun,he,Option.bind_some]

#print axioms execution
#print axioms distribution
end
end Frontend

end VerifiedGate
