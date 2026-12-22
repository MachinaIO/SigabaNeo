import PE.ExpLUT.Practical.Correctness.ListingLaw
import PE.ExpLUT.Practical.CircuitUniformSingle

/-! One generator produces all stage files. The proof also covers the executable, fixed-layout controller operating on the numerical request alone. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness.Listing
open SigabaNeo Cslib Cslib.Probability SigabaNeo.Lattices Compact PreimageSampling
open FinitePE BlockSampler CoinLoader ExpLUTSaved.Uniform
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
variable {p : Params}

abbrev Builder := Tables.Single Tables.encPacket id
abbrev Mode := ExpLUTSaved.Uniform.Schedule

variable {P : SpectralSampler.Profile p} {d : ℕ} (H : Fits p) (z : Initialized P factors)
    (a : ExpLUTSaved.Uniform.KeyNet.Matches (Tables.profileData p d) P)
    (mode : Mode)

/-- Keep the noncomputable complex profile inside an erased argument.
The program reads the public integer data and a proof of table validity. -/
@[noinline] def render {J : ExpLUTSaved.Uniform.KeyNet.InputData p}
    (H : Fits p) (valid : Initialized J.profile factors) (turns : ℕ)
    (mode : Mode) (j : StageId) : List Bool :=
  let n := max p.tMax (mode.extra+mode.retries)
  let image := Switch.build (Switch.board H valid (Tables.span mode),n)
  Switch.eval image (Tables.publicBits p turns p.tMax mode j)

@[macro_inline] def inputData : ExpLUTSaved.Uniform.KeyNet.InputData p :=
  ⟨Tables.profileData p d,Erased.mk P,by simpa only [Erased.out_mk] using a,
    0,p.mBar,Precision.unconditional _⟩

/-- Execute the generator on the public parameters. -/
@[macro_inline] def emit : Files :=
  render (J:=inputData a) H (Tables.ready z a) d mode

theorem emit_eq : emit H z a mode = Tables.run H z a p.tMax mode := rfl

/-- Keep layout construction inside the function. A fixed stage
specialization must not evaluate the large layout on module load. -/
@[noinline] def materialize {J : ExpLUTSaved.Uniform.KeyNet.InputData p}
    (H : Fits p) (valid : Initialized J.profile factors) (turns : ℕ)
    (mode : Mode) (j : StageId) : Tables.Packet :=
  (Portable.shape H valid (Tables.span mode),
    Tables.numeric p turns p.tMax mode j)

@[macro_inline] def supply (j : StageId) :=
  Tables.encPacket (materialize (J:=inputData a) H (Tables.ready z a) d mode j)

def request (j : StageId) := Tables.encPacket (Tables.packet H z a p.tMax mode j)

theorem materialize_eq (j : StageId) :
    materialize (J:=inputData a) H (Tables.ready z a) d mode j =
    Tables.packet H z a p.tMax mode j := by
  delta materialize Tables.packet inputData Tables.baseData
  rfl

theorem supply_eq : supply H z a mode = request H z a mode :=
  funext fun j => congrArg Tables.encPacket (materialize_eq H z a mode j)

def Produces (u : ℕ → Machine) (args code : Files) (C : Core p) : Prop :=
  ∀ j, Tables.Result u (args j) (code j) (select C j)

theorem output (u : Builder) :
    Produces u.machine (request H z a mode) (emit H z a mode) (Tables.wanted H z mode) :=
  fun j => u.stage H z a mode j (Tables.packet H z a p.tMax mode j) rfl

theorem from_bits (j : StageId) :
    Assembler.Implements (emit H z a mode j) (select (Tables.wanted H z mode) j) :=
  (Tables.concrete_stage H z a mode j).correct

theorem compiled (margin : Safe p) :
    Contract H (emit H z a mode) (Tables.wanted H z mode) :=
  scheduled H z mode margin (from_bits H z a mode)

theorem original (margin : Safe p) :
    Contract H (emit H z a Cached.classical) (FinitePE.core H P factors (generated P factors z)) :=
  contracted H (Correctness.original H P factors (generated P factors z)) margin
    fun j => (Tables.classical_program H z a j).correct

theorem plain (u : Builder) :
    Produces u.machine (request H z a Cached.classical) (emit H z a Cached.classical)
      (FinitePE.core H P factors (generated P factors z)) :=
  fun j => u.classical H z a j

theorem installed :
    Produces (fun _ => Tables.loaded H z a p.tMax mode)
      (Tables.publicBits p d p.tMax mode) (emit H z a mode) (Tables.wanted H z mode) :=
  Tables.concrete_stage H z a mode

theorem deterministic (u : Builder) (j : StageId) (n : ℕ)
    (hn : (request H z a mode j).length ≤ n) :
    (u.machine n).Deterministic ∧
    (u.machine n).run (request H z a mode j) = PMF.pure (emit H z a mode j) :=
  ⟨(output H z a mode u j).deterministic n,(output H z a mode u j).build n hn⟩

#print axioms output
#print axioms compiled
#print axioms original
#print axioms plain
#print axioms installed

end AdvancedEncryption.ExpLUT.Practical.Correctness.Listing
