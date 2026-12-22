import PE.ExpLUT.Practical.IR.Link
import PE.ExpLUT.Practical.Correctness.Deliver

/-! Executable lowering for the four-stage PE templates. The input graph is checked before a program is generated. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open SigabaNeo Cslib Cslib.Probability SigabaNeo.Lattices Compact PreimageSampling
open FinitePE BlockSampler ExpLUTSaved.Uniform Correctness
open ExpLUTIR (Bundle canonical exportProgram)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
variable {p : Params} {P : SpectralSampler.Profile p} {d : ℕ}

/-- Gate templates have public schedule parameters. The classical
template uses the project's exact 70-entry table. -/
inductive Template where
  | plain
  | indexed (profile : Extension.Profile) (extra : ℕ)
  | retry (profile : Extension.Profile) (attempts : ℕ)

def Template.sampling : Template → Sampling
  | .plain => .plain
  | .indexed a n => .indexed a n
  | .retry a n => .retry a n

def Template.schedule : Template → ExpLUTSaved.Uniform.Schedule
  | .plain => Cached.classical
  | .indexed a n => .indexed a n
  | .retry a n => .retry a n

variable (H : Fits p) (z : Initialized P factors)
  (a : ExpLUTSaved.Uniform.KeyNet.Matches (Tables.profileData p d) P)

/-- Specialize after all input handles, projections, effects and
operation tags match. No unsupported graph is silently substituted.
The file functions are lazy in the stage selector. -/
@[macro_inline] def compile (mode : Template) (x : Bundle) : Option (Listing.Files × Listing.Files) :=
  if canonical x then
    some ((fun j => Listing.supply H z a mode.schedule j), (fun j => Listing.emit H z a mode.schedule j))
  else none

theorem refused (mode : Template) (x : Bundle) :
    compile H z a mode x = none ↔ x ≠ exportProgram := by
  simp [compile,ExpLUTIR.canonical_iff]

noncomputable section

theorem emitted_ready (s : Template) (u : Listing.Builder) (m : Safe p) :
    Listing.Ready u H (Listing.supply H z a s.schedule) (Listing.emit H z a s.schedule)
      (machine (configured H z s.sampling)) := by
  cases s with
  | plain =>
    rw [Template.sampling,plain]
    exact ⟨Listing.sourced_original H z a u m,
      Listing.read_put (Listing.emitted H z a Cached.classical)⟩
  | indexed b n =>
    rw [Template.sampling,indexed]
    exact Listing.ready H z a (.indexed b n) u m
  | retry b n =>
    rw [Template.sampling,retry]
    exact Listing.ready H z a (.retry b n) u m

/-- The fixed clocked generator and the direct emitter target the
semantics of the graph which passed validation. -/
theorem installed (s : Template) (u : Listing.Builder) (m : Safe p)
    {x : Bundle} {args files : Listing.Files} (ok : compile H z a s x = some (args,files)) :
    let c := configured H z s.sampling
    canonical x ∧ readCore c x = some (machine c) ∧ Listing.Ready u H args files (machine c) := by
  unfold compile at ok
  split at ok
  next pass =>
    cases ok
    exact ⟨pass,read_eq _ pass,emitted_ready H z a s u m⟩
  next => contradiction

theorem accepted (s : Template) {x : Bundle} (ok : canonical x) :
    compile H z a s x = some (Listing.supply H z a s.schedule, Listing.emit H z a s.schedule) := by
  rw [compile,ite_eq_left ok]

/-- The same clocked generator works across profiles, stages, retry
counts and predicates. Its input includes the public block layout. -/
theorem uniform :
    ∃ u : Listing.Builder, (∀ n, (u.machine n).descLen = (u.machine 0).descLen) ∧
      (∀ n, (u.machine n).time = u.c*(n+1)^u.e) ∧
      ∀ {q : Params} {P' : SpectralSampler.Profile q} {d' : ℕ} (h : Fits q)
        (init : Initialized P' factors)
        (spec : ExpLUTSaved.Uniform.KeyNet.Matches (Tables.profileData q d') P')
        (s : Template) (x : Bundle), Safe q → canonical x →
        ∃ args files, compile h init spec s x = some (args,files) ∧
          readCore (configured h init s.sampling) x = some (machine (configured h init s.sampling)) ∧
          Listing.Ready u h args files (machine (configured h init s.sampling)) := by
  obtain ⟨u⟩ := Tables.universal_packet
  refine ⟨u,u.constant,u.clock,?_⟩
  intro q p' t h init spec s x m ok
  exact ⟨_,_,accepted h init spec s ok,read_eq _ ok,emitted_ready h init spec s u m⟩

end
end AdvancedEncryption.ExpLUT.Practical.IR
