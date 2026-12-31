import PE.ExpLUT.ReductionKeyTrapSample
import PE.ExpLUT.ReductionKeyTrapShift

/-!
# The sampled perturbation through the product and the correction

This part of the circuit is deterministic once the perturbation has been written. Its result is
the key `MP12.finish` of the finite sampler with the simulated trapdoor.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle


open Samplers

variable {C : Consts} {σ : Registers C.D} {F : String → List ℕ} {env : String → ℕ}
  {m : MPKt C.D C.κ} {Fb : BP (Pos C.κ)} {Rh : SimMat (Wb C.D) (Jh C.D) (setting C.D)}

/-- Data used after sampling, including zeroed accumulation buffers. -/
structure Ready (D : Dims) {κ : ℕ} (σ : Registers D) (m : MPKt D κ) (Fb : BP (Pos κ))
    (Rh : SimMat (Wb D) (Jh D) (setting D)) : Prop where
  mpk : ListAt D (σ .mpk) (mpkList m)
  g0 : ∀ q < C2 D, σ .g0 q = Key.g0F D q
  af : MatAtK D (σ .Acur) 0 (keyPK (helperMap D) m Fb)
  vr : VBlocks D m Fb Rh (σ .Vr)
  tx : ZeroAt D (σ .Tx) (nLp D)
  tg : ZeroAt D (σ .tg) (2 ^ D.b)
  up : ZeroAt D (σ .up) (C2 D)

theorem Ready.write (h : Ready C.D σ m Fb Rh) (f : ℕ → Rg C.D) :
    Ready C.D (Function.update σ .key f) m Fb Rh := by
  constructor
  · rw [Function.update_of_ne (by decide)]; exact h.mpk
  · rw [Function.update_of_ne (by decide)]; exact h.g0
  · rw [Function.update_of_ne (by decide)]; exact h.af
  · rw [Function.update_of_ne (by decide)]; exact h.vr
  · rw [Function.update_of_ne (by decide)]; exact h.tx
  · rw [Function.update_of_ne (by decide)]; exact h.tg
  · rw [Function.update_of_ne (by decide)]; exact h.up

/-- The key of the finite sampler with the simulated trapdoor of `Rh`. -/
def finished (D : Dims) {κ : ℕ} (m : MPKt D κ) (Fb : BP (Pos κ))
    (Rh : SimMat (Wb D) (Jh D) (setting D)) (p : Keyt D) : Keyt D :=
  MP12.finish D m Fb (MP12.simulator D m Fb Rh) p

theorem finished_eq (D : Dims) {κ : ℕ} (m : MPKt D κ) (Fb : BP (Pos κ))
    (Rh : SimMat (Wb D) (Jh D) (setting D)) (p : Keyt D) :
    finished D m Fb Rh p =
      p + (Matrix.mulVec (MP12.simulator D m Fb Rh) (targetZ D m Fb p) : Keyt D) := by
  unfold finished MP12.finish MP12.correction targetZ
  rfl

def midRegs : List KB := decRegs ++ accRegsKey

theorem mid_subset : ∀ y ∈ midRegs.map KB.name, y ∈ trapNames := by decide +kernel

theorem middle (h : Ready C.D σ m Fb Rh) (p : Keyt C.D) (hk : σ .key = keyF C.D p) :
    ∃ τ, Runs C (decompose C ++ shift C) env σ τ ∧ Keeps midRegs σ τ ∧
      τ .key = keyF C.D (finished C.D m Fb Rh p) := by
  obtain ⟨σ1, e1, f1, hz⟩ := decomposeRun (env := env) h.mpk h.g0 h.af hk h.tg
  obtain ⟨σ2, e2, f2, v2⟩ := shiftRun (env := env) (Rh := Rh) (p := p)
    (by rw [f1 _ (by decide)]; exact h.vr) hz
    (by rw [f1 _ (by decide)]; exact h.tx) (by rw [f1 _ (by decide)]; exact h.up)
    ((f1 _ (by decide)).trans hk)
  refine ⟨σ2, e1.append e2, ?_, by rw [finished_eq]; exact v2⟩
  intro b hb
  simp only [midRegs, List.mem_append, not_or] at hb
  rw [f2 b hb.2, f1 b hb.1]

theorem middleRun (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store) (env : String → ℕ)
    (hF : KFits C F) (hr : KRep C F σ) (h : Ready C.D σ m Fb Rh)
    (ha : F "r.ans" = List.replicate C.Lans 0) (p : Keyt C.D) :
    ∃ G τ, Node.runAll (rcircuit C A kA a) kA HB (decompose C ++ shift C) env
        (Eg C (sampled C F p) ++ s.prefixed ap) = pure (Eg C G ++ s.prefixed ap) ∧
      KFits C G ∧ KRep C G τ ∧ ListAt C.D (τ .mpk) (mpkList m) ∧
      τ .key = keyF C.D (finished C.D m Fb Rh p) ∧
      G "r.ans" = List.replicate C.Lans 0 ∧ ∀ y ∉ trapNames, G y = F y := by
  let f := keyF C.D p
  have hr' : KRep C (sampled C F p) (Function.update σ .key f) := krep_upd hr .key f
  obtain ⟨τ, run, keep, value⟩ := middle (env := env) (h.write f) p (Function.update_self ..)
  obtain ⟨G, e, r, u⟩ := run A kA a s _ hr'
  have hu : ∀ y, (∀ b : KB, b.name ≠ y) → G y = F y := fun y hy ↦
    (u y hy).trans (Function.update_of_ne (hy .key).symm _ _)
  have hk : Keeps midRegs σ τ := by
    intro b hb
    rw [keep _ hb, Function.update_of_ne (show b ≠ .key from fun e ↦ hb (e ▸ (by decide)))]
  have he := krep_except (ws := midRegs) hr r hu hk
  refine ⟨G, τ, e, krep_fits hF r hu, r, ?_, value, ?_,
    fun y hy ↦ he y (fun h ↦ hy (mid_subset y h))⟩
  · rw [hk .mpk (by decide)]
    exact h.mpk
  · rw [he _ (by decide), ha]

end AdvancedCryptography.ExpLUT.Red.Key.Trap
