import PE.ExpLUT.Practical.Correctness.Compiled
import PE.ExpLUT.Practical.CircuitKeyComplete

/-! All four gate-compiled machines for the fixed-table implementation. A
single collection of gate lists covers all admissible runtime inputs and
physical replay tapes. The joint law retains the abort outputs. The
circuit-existence theorem is independent of parameter generation. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

open BlockSampler CoinLoader CoinLoader.Gates ExpLUTSaved

/-- A single choice of the four gate lists. Predicate, public data, and
randomness all remain runtime inputs. -/
structure Gates (C : Core p) where
  setup : Circuit C.setup
  key : Circuit C.keyGen
  enc : Circuit C.enc
  dec : Circuit C.dec

def Gates.machines {C : Core p} (G : Gates C) : Programs C :=
  programs G.setup G.key G.enc G.dec

def cost {C : Core p} (B : Programs C) :=
  B.setup.compile.cost + B.keyGen.compile.cost + B.enc.compile.cost + B.dec.compile.cost

def cap (H : Fits p) (C : Core p) (f : Factors) (u : ℕ) :=
  SetupNet.charge H f +
    EncNet.charge C.keyGen.coinCount C.keyGen.inputBound u C.keyGen.outputBound +
    EncNet.charge (encBits p) (EncNet.input H).bits (EncNet.work H f) (ctCode H).bits +
    EncNet.charge 0 (DecNet.input H).bits (DecNet.work H) 1

/-- Exact equivalence also applies to unauthorized programs. Only the
last two conclusions on the value of the output require authorization. -/
def Executes (H : Fits p) {C : Core p} (B : Programs C) : Prop :=
  ∀ (F : FinitePE.BP p) (x : Attr p) (b : Bool),
    let ω := wiring H F x b
    B.joint ω = C.tmJoint ω ∧
    (∀ tape ps pk pe pd : List Bool, tape.length = C.tapeLength →
      ps.length = C.setup.coinCount+2+B.setup.time →
      pk.length = C.keyGen.coinCount+2+B.keyGen.time →
      pe.length = C.enc.coinCount+2+B.enc.time →
      pd.length = C.dec.coinCount+2+B.dec.time →
      B.replay ω tape ps pk pe pd = pure (true, C.transcript ω tape)) ∧
    (F.result x = 0 → (∀ tape, Verdict b (C.transcript ω tape)) ∧
      (B.joint ω).toOuterMeasure (Wrong b) = 0)

def Realized (H : Fits p) (C : Core p) (f : Factors) (u : ℕ) :=
  ∃ G : Gates C, KeyNet.Complete C.keyGen u G.key ∧
    cost G.machines ≤ cap H C f u ∧ Executes H G.machines

variable (H : Fits p) {f : Factors} (body : KeyBody p f)

theorem executes (margin : Safe p) (B : Programs (protocol H body)) :
    Executes H B := by
  intro F x b
  have hw := valid H body F x b
  refine ⟨B.joint_eq _ hw, B.joint_fixed _ hw, ?_⟩
  intro auth
  rw [B.joint_eq _ hw]
  have h := verify H body margin F x b auth
  exact ⟨h.1,h.2.2⟩

theorem realize (margin : Safe p) {u : ℕ}
    (hk : ∃ k, KeyNet.Complete (protocol H body).keyGen u k) :
    Realized H (protocol H body) f u := by
  obtain ⟨k,hk⟩ := hk
  obtain ⟨a,e,d,ha,he,hd,_⟩ := compose H body margin k
  let G : Gates (protocol H body) := ⟨a,k,e,d⟩
  exact ⟨G,hk,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hk.cost) he.2.2.1)
    hd.2.2.1,executes H body margin G.machines⟩

variable {P : SpectralSampler.Profile p} (z : Initialized P f)
  (roots : KeyNet.Roots P)

include roots in
theorem classical (g : Factors) (margin : Safe p) :
    Realized H (FinitePE.core H P g (generated P f z)) g
      (KeyNet.work H (KeyNet.bodyCost p (KeyNet.publicWidth P) g)) :=
  realize H (original H P g (generated P f z)) margin (KeyNet.completeCore H z roots g)

include roots in
theorem extensions (a : Extension.Profile) (extra : ℕ) (margin : Safe p) :
    Realized H (Extension.indexedCore H P (generated P f z) a extra) factors
      (KeyNet.work H (KeyNet.Indexed.work p (KeyNet.publicWidth P) a extra)) :=
  realize H (indexed H P (generated P f z) a extra) margin
    (KeyNet.completeIndexed H z roots a extra)

include roots in
theorem columns (a : Extension.Profile) (r : ℕ) (margin : Safe p) :
    Realized H (ColumnRetry.core H P (generated P f z) r a) factors
      (KeyNet.work H (KeyNet.Indexed.retryWork p (KeyNet.publicWidth P) a r)) :=
  realize H (retried H P (generated P f z) a r) margin
    (KeyNet.completeRetry H z roots a r)

/-- The concrete core is specified by name, so these conclusions also
check that all the codecs, tables, offsets and attempt counts agree. -/
def Built (H : Fits p) (C : Core p) := ∃ u, Realized H C factors u

theorem small_machines :
    Built small_fits smallPE ∧ Built small_fits ColumnRetry.small23 :=
  ⟨⟨_,classical small_fits smallInitialized KeyNet.smallRoots factors small_safe⟩,
   ⟨_,columns small_fits smallInitialized KeyNet.smallRoots Extension.short 23 small_safe⟩⟩

theorem noisy_machines :
    Built noisy_fits noisyPE ∧ Built noisy_fits ColumnRetry.noisy23 :=
  ⟨⟨_,classical noisy_fits noisyInitialized KeyNet.noisyRoots factors noisy_safe⟩,
   ⟨_,columns noisy_fits noisyInitialized KeyNet.noisyRoots Extension.short 23 noisy_safe⟩⟩

theorem calendar_machines :
    Built calendar_fits calendarPE ∧ Built calendar_fits Extension.calendarFivePE ∧
    Built calendar_fits ColumnRetry.calendar23 ∧ Built calendar_fits ColumnRetry.calendar64 :=
  ⟨⟨_,classical calendar_fits calendarInitialized KeyNet.calendarRoots factors calendar_safe⟩,
   ⟨_,extensions calendar_fits calendarInitialized KeyNet.calendarRoots Extension.long 4
      calendar_safe⟩,
   ⟨_,columns calendar_fits calendarInitialized KeyNet.calendarRoots Extension.long 23
      calendar_safe⟩,
   ⟨_,columns calendar_fits calendarInitialized KeyNet.calendarRoots Extension.long 64
      calendar_safe⟩⟩

#print axioms executes
#print axioms realize
#print axioms classical
#print axioms extensions
#print axioms columns
#print axioms small_machines
#print axioms noisy_machines
#print axioms calendar_machines
end
end AdvancedEncryption.ExpLUT.Practical.Correctness
