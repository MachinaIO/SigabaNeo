import PE.ExpLUT.Practical.PracticalMachine
import PE.ExpLUT.Practical.Params

/-!
# Four finite stages with saved tapes

The joint law retains all intermediate words. Inputs to later stages are computed
from earlier outputs by deterministic wiring. This makes correlations through the
setup result explicit even when the key and encryption use independent coin tapes.
Each choice of the four bounded maps still needs its own algorithmic refinement.
-/

namespace AdvancedEncryption.ExpLUT.Practical

open SigabaNeo Cslib Cslib.Probability

/-- An encoded algorithm with a fixed allocation of logical coin bits. -/
structure Stage where
  inputBound : ℕ
  coinCount : ℕ
  outputBound : ℕ
  eval : List Bool → List Bool → List Bool
  bounded : ∀ x c, (eval x c).length ≤ outputBound

/-- A profile-indexed collection of encoded maps. Decryption has no logical coins. -/
structure Core (p : Params) where
  setup : Stage
  keyGen : Stage
  enc : Stage
  dec : Stage
  deterministic : dec.coinCount = 0

noncomputable section
namespace Stage

variable (s : Stage)

def tm : Machine := FiniteTM.compile s.inputBound s.coinCount s.outputBound s.eval

def law (x : List Bool) : PMF (List Bool) :=
  (BitString.uniformList s.coinCount).map (s.eval x)

theorem clock : s.tm.time = s.coinCount + s.inputBound + s.outputBound + 2 := rfl

theorem run (x : List Bool) (hx : x.length ≤ s.inputBound) : s.tm.run x = s.law x :=
  FiniteTM.compile_run _ _ _ _ _ hx (fun c _ => s.bounded x c)

theorem fixed (x c padding : List Bool) (hx : x.length ≤ s.inputBound)
    (hc : c.length = s.coinCount) (hp : x.length + (s.eval x c).length + 2 ≤ padding.length) :
    FiniteTM.replay s.tm x (c ++ padding) = pure (true, s.eval x c) :=
  FiniteTM.compile_fixed _ _ _ _ _ _ _ hx hc (s.bounded x c) hp

/-- The halt flag is true for every physical tape of exactly the machine clock length. -/
theorem fixed_clock (x tape : List Bool) (hx : x.length ≤ s.inputBound)
    (ht : tape.length = s.tm.time) :
    FiniteTM.replay s.tm x tape = pure (true, s.eval x (tape.take s.coinCount)) := by
  have bound := s.bounded x (tape.take s.coinCount)
  rw [clock] at ht
  have h := s.fixed x (tape.take s.coinCount) (tape.drop s.coinCount) hx
    (by rw [List.length_take]; omega) (by rw [List.length_drop]; omega)
  rwa [List.take_append_drop] at h

theorem deterministic (h : s.coinCount = 0) : s.tm.Deterministic := by
  rw [tm, h]
  exact FiniteTM.compile_deterministic _ _ _

theorem run_det (h : s.coinCount = 0) (x : List Bool) (hx : x.length ≤ s.inputBound) :
    s.tm.run x = PMF.pure (s.eval x []) := by
  rw [run s x hx, law, h, BitString.uniformList_zero, PMF.pure_map]

theorem mem_law (x c : List Bool) (hc : c.length = s.coinCount) :
    s.eval x c ∈ (s.law x).support :=
  (PMF.mem_support_map_iff _ _ _).mpr ⟨c, BitString.mem_support_uniformList_iff.mpr hc, rfl⟩

theorem length_of_mem_law {x y : List Bool} (hy : y ∈ (s.law x).support) :
    y.length ≤ s.outputBound := by
  obtain ⟨c, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  exact s.bounded x c

#print axioms clock
#print axioms run
#print axioms fixed
#print axioms fixed_clock
#print axioms deterministic
#print axioms run_det
#print axioms mem_law
#print axioms length_of_mem_law

end Stage

namespace Core

variable {p : Params} (C : Core p)

def tmSetup : Machine := C.setup.tm
def tmKeyGen : Machine := C.keyGen.tm
def tmEnc : Machine := C.enc.tm
def tmDec : Machine := C.dec.tm

theorem tmSetup_run (x : List Bool) (hx : x.length ≤ C.setup.inputBound) :
    C.tmSetup.run x = C.setup.law x := C.setup.run x hx

theorem tmKeyGen_run (x : List Bool) (hx : x.length ≤ C.keyGen.inputBound) :
    C.tmKeyGen.run x = C.keyGen.law x := C.keyGen.run x hx

theorem tmEnc_run (x : List Bool) (hx : x.length ≤ C.enc.inputBound) :
    C.tmEnc.run x = C.enc.law x := C.enc.run x hx

theorem tmDec_run (x : List Bool) (hx : x.length ≤ C.dec.inputBound) :
    C.tmDec.run x = PMF.pure (C.dec.eval x []) := C.dec.run_det C.deterministic x hx

theorem tmDec_deterministic : C.tmDec.Deterministic := C.dec.deterministic C.deterministic

/-- The predicate, attribute and message can be captured by the wiring functions. -/
structure Wiring where
  setupInput : List Bool
  keyInput : List Bool → List Bool
  encInput : List Bool → List Bool
  decInput : List Bool → List Bool → List Bool → List Bool

/-- Only the words in the support of the preceding calls have to fit. -/
structure Wiring.Valid (w : Wiring) (C : Core p) : Prop where
  setup : w.setupInput.length ≤ C.setup.inputBound
  keyGen : ∀ a ∈ (C.setup.law w.setupInput).support,
    (w.keyInput a).length ≤ C.keyGen.inputBound
  enc : ∀ a ∈ (C.setup.law w.setupInput).support,
    (w.encInput a).length ≤ C.enc.inputBound
  dec : ∀ a ∈ (C.setup.law w.setupInput).support,
    ∀ k ∈ (C.keyGen.law (w.keyInput a)).support,
    ∀ t ∈ (C.enc.law (w.encInput a)).support,
    (w.decInput a k t).length ≤ C.dec.inputBound

abbrev Transcript := List Bool × List Bool × List Bool × List Bool

def tmJoint (w : Wiring) : PMF Transcript :=
  (C.tmSetup.run w.setupInput).bind fun a =>
  (C.tmKeyGen.run (w.keyInput a)).bind fun k =>
  (C.tmEnc.run (w.encInput a)).bind fun t =>
  (C.tmDec.run (w.decInput a k t)).map fun d => (a, k, t, d)

def joint (w : Wiring) : PMF Transcript :=
  (C.setup.law w.setupInput).bind fun a =>
  (C.keyGen.law (w.keyInput a)).bind fun k =>
  (C.enc.law (w.encInput a)).bind fun t =>
  PMF.pure (a, k, t, C.dec.eval (w.decInput a k t) [])

/-- Equality of the joint distributions also gives equality under any postprocessing. -/
theorem joint_run (w : Wiring) (h : w.Valid C) : C.tmJoint w = C.joint w := by
  rw [tmJoint, joint, C.tmSetup_run _ h.setup]
  apply PMF.bind_congr_on_support
  intro a ha
  rw [C.tmKeyGen_run _ (h.keyGen a ha)]
  apply PMF.bind_congr_on_support
  intro k hk
  rw [C.tmEnc_run _ (h.enc a ha)]
  apply PMF.bind_congr_on_support
  intro t ht
  rw [C.tmDec_run _ (h.dec a ha k hk t ht), PMF.pure_map]

/-- Execute the three randomized stages on a single concatenated logical tape. -/
def transcript (w : Wiring) (tape : List Bool) : Transcript :=
  let a := C.setup.eval w.setupInput (tape.take C.setup.coinCount)
  let rest := tape.drop C.setup.coinCount
  let k := C.keyGen.eval (w.keyInput a) (rest.take C.keyGen.coinCount)
  let t := C.enc.eval (w.encInput a) (rest.drop C.keyGen.coinCount)
  (a, k, t, C.dec.eval (w.decInput a k t) [])

def tapeLength := C.setup.coinCount + (C.keyGen.coinCount + C.enc.coinCount)

/-- The single-stream law is identical to three independent logical tape draws. -/
theorem joint_tape (w : Wiring) :
    C.joint w = (BitString.uniformList C.tapeLength).map (C.transcript w) := by
  simp only [joint, Stage.law, PMF.bind_map, Function.comp_def]
  let next := fun (s k e : List Bool) =>
    let a := C.setup.eval w.setupInput s
    let key := C.keyGen.eval (w.keyInput a) k
    let ct := C.enc.eval (w.encInput a) e
    PMF.pure (a, key, ct, C.dec.eval (w.decInput a key ct) [])
  refine Eq.trans ?_ (BitString.uniformList_bind_split C.setup.coinCount
    (C.keyGen.coinCount + C.enc.coinCount)
    (fun s rest => next s (rest.take C.keyGen.coinCount) (rest.drop C.keyGen.coinCount))).symm
  apply PMF.bind_congr_on_support
  intro s _
  exact (BitString.uniformList_bind_split C.keyGen.coinCount C.enc.coinCount (next s)).symm

theorem tmJoint_tape (w : Wiring) (h : w.Valid C) :
    C.tmJoint w = (BitString.uniformList C.tapeLength).map (C.transcript w) :=
  (C.joint_run w h).trans (C.joint_tape w)

/-- Replay all four transition tables. Each suffix supplies coins for the input scan,
output emission and halt, after that stage has consumed its share of the logical tape. -/
def tmTranscript (w : Wiring) (tape ps pk pe pd : List Bool) :
    ProbComp (Bool × Transcript) := do
  let (hs, a) ← FiniteTM.replay C.tmSetup w.setupInput (tape.take C.setup.coinCount ++ ps)
  let rest := tape.drop C.setup.coinCount
  let (hk, k) ← FiniteTM.replay C.tmKeyGen (w.keyInput a) (rest.take C.keyGen.coinCount ++ pk)
  let (he, t) ← FiniteTM.replay C.tmEnc (w.encInput a) (rest.drop C.keyGen.coinCount ++ pe)
  let (hd, d) ← FiniteTM.replay C.tmDec (w.decInput a k t) pd
  return (hs && hk && he && hd, a, k, t, d)

/-- Pointwise agreement of the whole transcript on every logical tape, with arbitrary
physical padding. All four machines halt. -/
theorem joint_fixed (w : Wiring) (h : w.Valid C) (tape ps pk pe pd : List Bool)
    (ht : tape.length = C.tapeLength)
    (hs : ps.length = C.setup.inputBound + C.setup.outputBound + 2)
    (hk : pk.length = C.keyGen.inputBound + C.keyGen.outputBound + 2)
    (he : pe.length = C.enc.inputBound + C.enc.outputBound + 2)
    (hd : pd.length = C.dec.inputBound + C.dec.outputBound + 2) :
    C.tmTranscript w tape ps pk pe pd = pure (true, C.transcript w tape) := by
  let s := tape.take C.setup.coinCount
  let rest := tape.drop C.setup.coinCount
  let r := rest.take C.keyGen.coinCount
  let e := rest.drop C.keyGen.coinCount
  let a := C.setup.eval w.setupInput s
  let k := C.keyGen.eval (w.keyInput a) r
  let t := C.enc.eval (w.encInput a) e
  unfold tapeLength at ht
  have hsc : s.length = C.setup.coinCount := by simp only [s, List.length_take]; omega
  have hkc : r.length = C.keyGen.coinCount := by
    simp only [r, rest, List.length_take, List.length_drop]; omega
  have hec : e.length = C.enc.coinCount := by
    simp only [e, rest, List.length_drop]; omega
  have ha := C.setup.mem_law w.setupInput s hsc
  have hkey := C.keyGen.mem_law (w.keyInput a) r hkc
  have hct := C.enc.mem_law (w.encInput a) e hec
  have first := C.setup.fixed w.setupInput s ps h.setup hsc (by
    have := C.setup.bounded w.setupInput s
    have := h.setup
    omega)
  have second := C.keyGen.fixed (w.keyInput a) r pk (h.keyGen a ha) hkc (by
    have := C.keyGen.bounded (w.keyInput a) r
    have := h.keyGen a ha
    omega)
  have third := C.enc.fixed (w.encInput a) e pe (h.enc a ha) hec (by
    have := C.enc.bounded (w.encInput a) e
    have := h.enc a ha
    omega)
  have last := C.dec.fixed (w.decInput a k t) [] pd (h.dec a ha k hkey t hct)
    C.deterministic.symm (by
      have := C.dec.bounded (w.decInput a k t) []
      have := h.dec a ha k hkey t hct
      omega)
  rw [List.nil_append] at last
  dsimp only [t, k, a, e, r, rest, s] at first second third last
  simp only [tmTranscript, tmSetup, tmKeyGen, tmEnc, tmDec, first, second, third, last, pure_bind]
  rfl

#print axioms tmSetup_run
#print axioms tmKeyGen_run
#print axioms tmEnc_run
#print axioms tmDec_run
#print axioms tmDec_deterministic
#print axioms joint_run
#print axioms joint_tape
#print axioms tmJoint_tape
#print axioms joint_fixed

end Core
end
end AdvancedEncryption.ExpLUT.Practical
