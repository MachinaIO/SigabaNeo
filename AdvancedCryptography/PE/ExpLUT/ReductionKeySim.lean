import PE.ExpLUT.ReductionKeySimMul
import PE.ExpLUT.ReductionKeySimRounds
import PE.ExpLUT.ReductionKeyLut

/-!
# Running the simulated evaluation of the key channel

The loop carries one public matrix and its corresponding simulation matrix. In every
iteration the two matrices first advance to the input product, then to all the blocks
of the automorphism rounds, and finally to the two lookup sums. The initial head
provides the read-only data and the zero buffer for the first simulation matrix.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Sim

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle


set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

variable {D : Dims} {κ : ℕ} {C : Consts} {F₀ : String → List ℕ} {env : String → ℕ}
  {σ₀ σ : Mem C.D} {m : MPKt C.D C.κ} {ct : CTt C.D C.κ} {zr : Bits C.D C.κ}
  {Fb : BP (Pos C.κ)} {x : Pos C.κ → ℕ}

/-- The invariant at the beginning of iteration `i`. -/
def EvalAt (m : MPKt D κ) (ct : CTt D κ) (x : Pos κ → ℕ) (zr : Bits D κ)
    (Fb : BP (Pos κ)) (i : ℕ) (σ : Mem D) : Prop :=
  MatAtK D (σ .Acur) 0 (evalPKAt Fb (evalPub (helperMap D) m) i) ∧
  SimAt D (σ .R) 0 (simEvalAt Fb (evalPub (helperMap D) m) (evalData (helperMap D) m ct)
    x (simFreshOf (helperMap D) (program zr)) i)

/-- Once the input product is in block zero, run the automorphism rounds and lookup. -/
theorem seqRoundsLut {A : Mat C.D} {R : RMat C.D} {μ : Rg C.D} {coef : ℕ → Rg C.D}
    (h : HeadOut C F₀ σ₀ m ct x zr Fb) (hf : Frame σ₀ σ simW)
    (hA : MatAtK C.D (σ .Ar) 0 A) (hR : SimAt C.D (σ .Rr) 0 R) (hμ : σ .mu2 0 = μ)
    (hcoef : ∀ j < 2 ^ C.D.b, σ .coef j = coef j) :
    Seq C F₀ env (rounds C :: lutSeg C) σ (fun τ ↦ Frame σ₀ τ simW ∧
      MatAtK C.D (τ .Acur) 0 (lutPK (evalPub (helperMap C.D) m).aut coef A) ∧
      SimAt C.D (τ .R) 0 (simLut (evalPub (helperMap C.D) m).aut coef A
        (evalData (helperMap C.D) m ct).aut (simFreshOf (helperMap C.D) (program zr)).aut μ R)) := by
  refine Seq.cons (runRounds (m := m) (ct := ct) (zr := zr) ?_ ?_ ?_ hμ hA hR) ?_
  · rw [hf .mpk (by decide)]; exact h.mpk
  · rw [hf .ct (by decide)]; exact h.ct
  · rw [hf .Zm (by decide)]; exact h.zm
  rintro τ ⟨hτ, hb⟩
  have hf' : Frame σ₀ τ simW := hf.trans (hτ.weaken (by decide))
  refine Run.mono (seqLut C F₀ env τ (evalPub (helperMap C.D) m).aut coef A
    (evalData (helperMap C.D) m ct).aut (simFreshOf (helperMap C.D) (program zr)).aut μ R
    h.zbit ?_ ?_ ?_ ?_ (fun j hj ↦ (hb j hj).1) (fun j hj ↦ (hb j hj).2)) ?_
  · rw [hf' .e10 (by decide)]; exact h.e10
  · rw [hf' .e01 (by decide)]; exact h.e01
  · rw [hf' .zero (by decide)]; exact h.zero
  · rw [hτ .coef (by decide)]; exact hcoef
  · rintro ρ ⟨hρ, hout⟩
    exact ⟨hf'.trans hρ, hout⟩

set_option maxHeartbeats 800000 in
theorem seqBody {i : Pos C.κ} (hi : env "i" = i)
    (h : HeadOut C F₀ σ₀ m ct x zr Fb) (hf : Frame σ₀ σ simW)
    (hprev : EvalAt m ct x zr Fb i σ) :
    Seq C F₀ env (body C) σ (fun τ ↦ Frame σ₀ τ simW ∧ EvalAt m ct x zr Fb (i + 1) τ) := by
  have hread : Fb.read i = i := Fin.ext (h.read i i.isLt)
  unfold body
  refine Seq.append (seqMul hi h hf hprev.1 hprev.2) ?_
  rintro τ ⟨hτ, ha, hr, hμ, hc⟩
  rw [hread] at hμ
  refine Run.mono (seqRoundsLut h (hf.trans hτ) ha hr hμ hc) ?_
  rintro ρ ⟨hρ, hout⟩
  refine ⟨hρ, ?_⟩
  rw [EvalAt, evalPKAt, simEvalAt, hread]
  exact hout

theorem seqSim (h : HeadOut C F₀ σ₀ m ct x zr Fb) :
    Seq C F₀ env (simSeg C) σ₀ (fun τ ↦ Frame σ₀ τ simW ∧
      MatAtK C.D (τ .Acur) 0 (keyPK (helperMap C.D) m Fb) ∧
      SimAt C.D (τ .R) 0 (simKey (helperMap C.D) m Fb ct x (progOf zr))) := by
  let I (i : ℕ) (τ : Mem C.D) := Frame σ₀ τ simW ∧ EvalAt m ct x zr Fb i τ
  rw [simSeg_eq]
  refine Seq.append (runInitial h.mpk (read_R0 h.zm) (h.scratch .R (by decide))) ?_
  rintro τ ⟨hf, hA, hR⟩
  refine Seq.cons (Run.loop (m := C.κ) I (by intro; simIx) ⟨hf, hA, hR⟩ ?_) ?_
  · rintro i hi ρ ⟨hf', hprev⟩
    exact seqBody (i := ⟨i, hi⟩) (bv_eq _ _ _) h hf' hprev
  · rintro ρ ⟨hf', hout⟩
    refine Seq.nil ⟨hf', ?_⟩
    rw [keyPK, evalPK, simKey, simEval, h.T]
    exact hout

end AdvancedCryptography.ExpLUT.Red.Key.Sim

namespace AdvancedCryptography.ExpLUT.Red.Key

open Arch Dim Arch.EncRun

/-- The first three nodes of the key channel's middle segment implement simulated evaluation. -/
theorem simLoopSpec : SimLoopSpec := by
  intro C A kA a s env F σ m ct x zr Fb _ h
  exact Sim.Seq.result (A := A) (kA := kA) (a := a) (s := s)
    (Q := fun τ ↦ MatAtK C.D (τ .Acur) 0 (keyPK (helperMap C.D) m Fb) ∧
      SimAt C.D (τ .R) 0 (simKey (helperMap C.D) m Fb ct x (progOf zr)))
    (Sim.seqSim (env := env) h) h.fits h.rep

end AdvancedCryptography.ExpLUT.Red.Key

end
