import PE.ExpLUT.ReductionGoals
import PE.ExpLUT.HidingLaws
import PE.ExpLUT.HidingCoins

/-!
# The simulated key law

The simulated key generator computes the matrix from the selected attribute,
the programming bits and the public view. Its random perturbation is
independent of the selection. For each unauthorized predicate its output
is close to the public Gaussian used in the game proof.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Cslib.Probability Dim Samplers Arch Bounds
open AdvancedCryptography.PE AdvancedCryptography.PE.BranchingProgram

section Law

variable (S : ℕ) (hS : 0 < S)

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

/-- The simulated sampler reads a fresh independent tape on each key query. -/
def keyCoinLaw : ∀ κ : ℕ, MPKt (dims S κ) κ → CTt (dims S κ) κ → (Pos κ → ℕ) →
    (PrI (setting (dims S κ)) (Pos κ) → Wb (dims S κ) → Bool) → (PC S κ hS).Desc → PMF (List Bool)
  | 0 => fun _ _ _ _ _ => PMF.pure []
  | t + 1 => fun mpk ct x zr F =>
      let f := Predicate.bp hS (F : LayeredProgram (Symbol w8) S t)
      (MP12.simLaw (dims S (t + 1)) mpk f (MP12.level S (t + 1))
        (simKey (helperMap (dims S (t + 1))) mpk f ct x (progOf zr))).map
          (skWord (dims S (t + 1)) mpk)

/-- The programming bits of the selection coins. -/
def zrOf (S κ : ℕ) (cs : List Bool) : PrI (setting (dims S κ)) (Pos κ) → Wb (dims S κ) → Bool :=
  (selView (dims S κ) κ (floodBits S κ) cs).2.2.2.2

/-- The state retained by selection determines the simulated trapdoor. -/
def keyR (κ : ℕ) : KeyR S κ hS := fun inst σ =>
  keyCoinLaw S hS κ (view S κ inst σ).1 (view S κ inst σ).2 (Predicate.attr σ.1)
    (zrOf S κ σ.2)

theorem keyR_close (t : ℕ) (inst : Bridge.CInst (Dk (t + 1)))
    (σ : Growing.Attribute (t + 1) × List Bool) (Cd : (Hide.PK (t + 1)).Desc)
    (hF : (Hide.PK (t + 1)).eval Cd σ.1 = false) :
    CloseTo (keyR Sw Growing.width_pos (t + 1) inst σ Cd)
      (Hide.keyWI (t + 1) (view Sw (t + 1) inst σ).1 Cd) (MP12.finiteError (t + 1)) := by
  have hout : Growing.output Growing.width_pos (t + 1) Cd σ.1 = true := by
    have : (!Growing.output Growing.width_pos (t + 1) Cd σ.1) = false := hF
    simpa using this
  let F : LayeredProgram (Symbol w8) Sw t := Cd
  let v := selView (Dk (t + 1)) (t + 1) (floodBits Sw (t + 1)) σ.2
  have h := MP12.simLaw_spec Sw (t + 1) (Predicate.bp Growing.width_pos F) Sw
    (redPub inst v.1 v.2.1 v.2.2.1) (Predicate.attr σ.1) v.2.2.2.2
    (redCore inst v.1 v.2.1 v.2.2.1) v.2.2.2.1 (Predicate.bp_wf Growing.width_pos F)
    rfl le_rfl (Predicate.attr_lt_nsym Growing.width_pos F σ.1)
    ((Predicate.eval_bp_eq_one_iff Growing.width_pos F σ.1).mpr hout)
  simp only [keyR, keyCoinLaw, Hide.keyWI]
  exact h.2.map (skWord (Dk (t + 1)) (view Sw (t + 1) inst σ).1)

end Law

/-! ### The run of the circuit -/

/-- **The run of the own code `key`** (the remaining part of `KeyLaw`): for a selected secret
`σ = (x, cs)` and the word of a predicate `C` that does not authorize `x`, the own algorithm `key`
followed by `clear1`, run on the encoding of the state with the query word in `r.q` and `r.ql`,
draws its Gaussian perturbation and leaves the encoding with the answer word of `keyCoinLaw` in `r.ans` and
`r.al`. -/
def KeyRun (S : ℕ) (hS : 0 < S) : Prop :=
  ∀ (C : Consts) (hC : C.S = S) (A : Implementation) (kA : ℕ) (a : Algorithm)
    (inst : Bridge.CInst C.D) (il : ℕ) (env : String → ℕ) (st : St C.κ) (s : Store)
    (σ : Growing.Attribute C.κ × List Bool) (Cd : (PC S C.κ hS).Desc),
    1 ≤ C.κ → WideEnough C → Good C st → st.sec = some σ →
    (PC S C.κ hS).eval Cd σ.1 = false → (SigabaNeo.DSL.bits Cd).length ≤ C.L →
    (Node.run (rcircuit C A kA a) kA HB (.seq [ownNode C "key", clear1 C]) env
        (withQuery C (SigabaNeo.DSL.bits Cd) (encS C inst il st s))).run =
      (keyCoinLaw S hS C.κ (view S C.κ (hC ▸ inst) σ).1 (view S C.κ (hC ▸ inst) σ).2
          (Predicate.attr σ.1) (zrOf S C.κ σ.2) Cd).map fun ans =>
        some (withAns C ans (encS C inst il st s))

/-- **`KeyLaw` for the experiment's key law, from the run of the own code.** -/
theorem keyLaw_of_keyRun (h : KeyRun Sw Growing.width_pos) :
    KeyLaw Sw Growing.width_pos (keyR Sw Growing.width_pos) := h

end AdvancedCryptography.ExpLUT.Red

end
