import PE.ExpLUT.Practical.Correctness.Compilation

/-! Choose one transducer before choosing the family. Its joint output is the four serialized programs whose decoded machines implement the complete protocol. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness.Listing
open SigabaNeo Cslib Cslib.Probability SigabaNeo.Lattices Compact PreimageSampling
open FinitePE BlockSampler CoinLoader ExpLUTSaved.Uniform
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
variable {p : Params}

variable {P : SpectralSampler.Profile p} {d : ℕ} (H : Fits p) (z : Initialized P factors)
    (a : ExpLUTSaved.Uniform.KeyNet.Matches (Tables.profileData p d) P)
    (mode : Mode) (u : Builder)

/-- The identical transition function is used for Setup, KeyGen, Enc and
Dec. Each request supplies the layout, the numerical data and the stage. -/
noncomputable def generate (gen : ℕ → Machine) (args : Files) : PMF (List Bool × List Bool × List Bool × List Bool) :=
  let call := fun j => (gen (args j).length).run (args j)
  (call .setup).bind fun a => (call .keyGen).bind fun k =>
    (call .enc).bind fun e => (call .dec).map fun t => (a,k,e,t)

def tuple (code : Files) := (code .setup, code .keyGen, code .enc, code .dec)

variable {G : ℕ → Machine} {args code : Files} {C : Core p}
theorem generate_eq (h : Produces G args code C) :
    generate G args = PMF.pure (tuple code) := by
  simp only [generate,tuple,(h .setup).build _ le_rfl,(h .keyGen).build _ le_rfl,
    (h .enc).build _ le_rfl,(h .dec).build _ le_rfl,PMF.pure_bind,PMF.pure_map]

def Generated (u : Builder) (H : Fits p) (args code : Files) (C : Core p) : Prop :=
  Produces u.machine args code C ∧
  generate u.machine args = PMF.pure (tuple code) ∧
  Contract H code C

theorem produces (margin : Safe p) :
    Generated u H (request H z a mode) (emit H z a mode) (Tables.wanted H z mode) :=
  ⟨output H z a mode u,generate_eq (output H z a mode u),compiled H z a mode margin⟩

theorem produces_original (margin : Safe p) :
    Generated u H (request H z a Cached.classical) (emit H z a Cached.classical)
      (FinitePE.core H P factors (generated P factors z)) :=
  ⟨plain H z a u,generate_eq (plain H z a u),original H z a margin⟩

theorem sourced (margin : Safe p) :
    Generated u H (supply H z a mode) (emit H z a mode) (Tables.wanted H z mode) := by
  rw [supply_eq]
  exact produces H z a mode u margin

theorem sourced_original (margin : Safe p) :
    Generated u H (supply H z a Cached.classical) (emit H z a Cached.classical)
      (FinitePE.core H P factors (generated P factors z)) := by
  rw [supply_eq]
  exact produces_original H z a u margin

theorem single_machine :
    ∃ v : Builder, (∀ n, (v.machine n).descLen = (v.machine 0).descLen) ∧
      (∀ n, (v.machine n).time = v.c*(n+1)^v.e) ∧
      ∀ {P : Params} {profile : SpectralSampler.Profile P} {turns : ℕ} (h : Fits P)
        (init : Initialized profile factors)
        (data : ExpLUTSaved.Uniform.KeyNet.Matches (Tables.profileData P turns) profile)
        (s : Mode), Safe P →
      Generated v h (request h init data s) (emit h init data s) (Tables.wanted h init s) := by
  obtain ⟨v⟩ := Tables.universal_packet
  exact ⟨v,v.constant,v.clock,fun H Z A S => produces H Z A S v⟩

#print axioms generate_eq
#print axioms produces
#print axioms produces_original
#print axioms single_machine

end AdvancedEncryption.ExpLUT.Practical.Correctness.Listing
