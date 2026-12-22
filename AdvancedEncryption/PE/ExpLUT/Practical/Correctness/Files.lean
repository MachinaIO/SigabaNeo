import PE.ExpLUT.Practical.CircuitUniformExecute
import PE.ExpLUT.Practical.CircuitUniformPublic
import PE.ExpLUT.Practical.Correctness.Assembly

/-! Compile the four generated bit strings, including their physical tape budgets, and compose the resulting machines without a specification oracle. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness.Listing
open SigabaNeo Cslib Cslib.Probability SigabaNeo.Lattices Compact PreimageSampling
open FinitePE BlockSampler CoinLoader ExpLUTSaved.Uniform
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
variable {p : Params}

abbrev Files := StageId → List Bool

/-- The only input from the code generator is four bit strings. -/
def size (file : Files) (j : StageId) := (Assembler.decode (file j)).coins

noncomputable def machine (file : Files) (j : StageId) := Assembler.compile (file j)
noncomputable def joint (file : Files) (w : Core.Wiring) : PMF Core.Transcript :=
  ((machine file .setup).run w.setupInput).bind fun a =>
  ((machine file .keyGen).run (w.keyInput a)).bind fun k =>
  ((machine file .enc).run (w.encInput a)).bind fun t =>
  ((machine file .dec).run (w.decInput a k t)).map fun d => (a,k,t,d)

/-- The saved-tape wrapper splits the logical coins from the physical
suffix supplied to each machine. All stage inputs use the computed words. -/
noncomputable def replay (file : Files) (w : Core.Wiring)
    (tape ps pk pe pd : List Bool) : ProbComp (Bool × Core.Transcript) := do
  let (hs, a) ← FiniteTM.replay (machine file .setup) w.setupInput
    (tape.take (size file .setup) ++ ps)
  let rest := tape.drop (size file .setup)
  let (hk, k) ← FiniteTM.replay (machine file .keyGen) (w.keyInput a)
    (rest.take (size file .keyGen) ++ pk)
  let (he, t) ← FiniteTM.replay (machine file .enc) (w.encInput a)
    (rest.drop (size file .keyGen) ++ pe)
  let (hd, d) ← FiniteTM.replay (machine file .dec) (w.decInput a k t) pd
  return (hs && hk && he && hd, a, k, t, d)

noncomputable def padding (file : Files) (j : StageId) :=
  (machine file j).time - size file j

def Implements (file : Files) (C : Core p) : Prop :=
  ∀ j : StageId, Assembler.Implements (file j) (select C j)

variable {file : Files} {C : Core p} (h : Implements file C)

def decode (h : Implements file C) : Correctness.Gates C :=
  ⟨(h .setup).circuitFor,(h .keyGen).circuitFor,(h .enc).circuitFor,(h .dec).circuitFor⟩

theorem compile_eq (j : StageId) :
    machine file j = (CoinLoader.Gates.program (h j).circuitFor).compile :=
  (h j).compile_eq

theorem clock (j : StageId) :
    padding file j = (select C j).coinCount+2+
      (CoinLoader.Gates.program (h j).circuitFor).time := by
  rw [padding,compile_eq h,size,(h j).coins,CoinLoader.Program.compile,CoinLoader.clock]
  omega

theorem joint_eq (w : Core.Wiring) :
    joint file w = (decode h).machines.joint w := by
  rw [joint,compile_eq h .setup,compile_eq h .keyGen,compile_eq h .enc,compile_eq h .dec]
  rfl

theorem replay_eq (w : Core.Wiring) (t ps pk pe pd : List Bool) :
    replay file w t ps pk pe pd = (decode h).machines.replay w t ps pk pe pd := by
  rw [replay,compile_eq h .setup,compile_eq h .keyGen,compile_eq h .enc,compile_eq h .dec]
  simp only [size,(h .setup).coins,(h .keyGen).coins]
  rfl

include h in
theorem joint_exact (w : Core.Wiring) (hw : w.Valid C) : joint file w = C.tmJoint w := by
  rw [joint_eq h]
  exact (decode h).machines.joint_eq w hw

include h in
theorem replay_exact (w : Core.Wiring) (hw : w.Valid C)
    (t ps pk pe pd : List Bool) (ht : t.length=C.tapeLength)
    (hs : ps.length=padding file .setup) (hk : pk.length=padding file .keyGen)
    (he : pe.length=padding file .enc) (hd : pd.length=padding file .dec) :
    replay file w t ps pk pe pd = pure (true,C.transcript w t) := by
  rw [replay_eq h]
  rw [clock h] at hs hk he hd
  exact (decode h).machines.joint_fixed w hw t ps pk pe pd ht hs hk he hd

#print axioms clock
#print axioms joint_exact
#print axioms replay_exact

end AdvancedEncryption.ExpLUT.Practical.Correctness.Listing
