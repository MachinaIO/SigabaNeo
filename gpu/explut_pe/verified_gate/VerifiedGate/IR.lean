import VerifiedGate.FileSuite
import VerifiedGate.Packed
import PE.ExpLUT.Practical.IR.Compiler

/-! Lowering the checked IR to serialized files, parsed PTX, compiled tape machines and packed calendar semantics. -/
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
  {mode : IR.Template} {src : ExpLUTIR.Bundle} {args files : Listing.Files}
  (ok : IR.compile h init data mode src = some (args,files)) (margin : Safe p)
  (F : FinitePE.BP p) (x : Attr p) (b : Bool) (loc : Address)

def expected (c : IR.Config p) (g : ExpLUTIR.Bundle) (w : Core.Wiring) (bytes : ByteArray) :=
  if bytes.size * 8 = (IR.machine c).tapeLength then
    (IR.run c g w (Entropy.bits bytes)).map Core.record
  else none

/- Every execution of the specialized graph on the parsed PTX
program has this observation. Conversely, an execution exists, even
for an ill-sized input tape or an abort in any of the four stages. -/
include ok margin in
theorem path (raw : ByteArray) (out : Option _root_.ExpLUT.Transcript) :
    FileDriver.process (fromText source loc) (Listing.put files)
      (wiring h F x b).inputs raw out ↔
    out = expected (IR.configured h init mode.sampling) src (wiring h F x b) raw := by
  obtain ⟨u⟩ := Tables.universal_packet
  obtain ⟨pass,_,ready⟩ := IR.installed h init data mode u margin ok
  rw [FileDriver.path ready rfl F x b loc raw out,expected,IR.run_eq _ pass]
  rfl

/- The observation distribution includes the Setup, KeyGen, Enc and
Dec strings. The physical tape is uniformly random at this interface. -/
include ok margin in
theorem law (u : Listing.Builder) {s k e : ℕ}
    (sizes : Entropy.Words (IR.machine (IR.configured h init mode.sampling)) s k e)
    (run : Listing.Files → ByteArray → Option _root_.ExpLUT.Transcript)
    (runs : ∀ raw, FileDriver.process (fromText source loc) (Listing.put files)
      (wiring h F x b).inputs raw (run files raw)) :
    let c := IR.configured h init mode.sampling
    let w := wiring h F x b
    FileDriver.experiment u args ((s+k+e)*8) run =
      (BitString.uniformList (IR.machine c).tapeLength).map
        (fun t => (IR.run c src w t).map Core.record) := by
  obtain ⟨pass,_,ready⟩ := IR.installed h init data mode u margin ok
  dsimp only
  rw [FileDriver.end_to_end ready F x b loc sizes run runs,
    Core.tmJoint_tape _ _ (ready.generated.2.2.valid F x b),PMF.map_comp]
  simp only [IR.run_eq _ pass,Option.map_some]
  rfl

/- Packed calendar schedules and the verified sequential backend
consume the same graph and tape. This statement is above the GPU
compiler for the optimized implementation. -/
theorem packed {n : ℕ} {g : Bool} (program : Correctness.Gates (Radix.select g n))
    (pass : ExpLUTIR.canonical src) (xx : Attr calendar) (msg : Bool) (a : Address)
    (order : Bus.Channel n → CalendarTape.Device.Plan) (bus : Bus.Channel n)
    (guard : g = true ∨ ¬Call.excluded bus.view) :
    let z := IR.run (IR.calendarFFT g n) src (wiring calendar_fits Block.date xx msg) (Call.input bus.view)
    z = some (Bus.Channel.observe order g xx msg bus) ∧
      ∀ out, Radix.onBytes (g:=g) (r:=n) program xx msg a bus.view out ↔ out = z.map Core.record := by
  dsimp only
  rw [IR.run_eq _ pass,IR.fast_eq]
  have eqsel : (if g then Call.machine Call.admissible n else RadixTwo.calendarProtocol n) = Radix.select g n := rfl
  rw [eqsel]
  refine ⟨?_,fun out => Radix.transcript (g:=g) (r:=n) program xx msg a bus.view out⟩
  cases g
  · rw [Bus.Channel.original order xx msg bus (guard.resolve_left (by decide))]
    rfl
  · rw [Bus.Channel.pointwise]
    rfl

#print axioms path
#print axioms law
#print axioms packed
end
end Frontend

end VerifiedGate
