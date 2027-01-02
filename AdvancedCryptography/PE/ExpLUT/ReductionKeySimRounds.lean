import PE.ExpLUT.ReductionKeySimAut
import PE.ExpLUT.ReductionKeySimAutPK

/-!
# The paired public and simulation rounds

Round `t` starts with `2 ^ t` valid blocks. During the inner loop the same blocks can
already be read at round `t + 1`, and each pair of calls appends the next block.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Sim

open SigabaNeo.Encode

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle


set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

variable {D : Dims} {κ : ℕ} {t j : ℕ}

def roundWrites : List KB := [.Ak, .VA, .Mid, .VM, .Ar, .Rp, .Gc, .g2, .VC, .Rr, .sv, .mj]

def roundA (m : MPKt D κ) (A : Mat D) (t j : ℕ) : Mat D :=
  roundsPK (evalPub (helperMap D) m).aut A t j

def roundR (m : MPKt D κ) (ct : CTt D κ) (zr : Bits D κ) (A : Mat D) (μ : Rg D)
    (R : RMat D) (t j : ℕ) : RMat D :=
  simRounds (evalPub (helperMap D) m).aut A (evalData (helperMap D) m ct).aut
    (simFreshOf (helperMap D) (program zr)).aut μ R t j

/-- The first `n` pairs of blocks have the values for round `t`. -/
def Blocks (m : MPKt D κ) (ct : CTt D κ) (zr : Bits D κ) (A : Mat D) (μ : Rg D) (R : RMat D)
    (t n : ℕ) (σ : Mem D) : Prop :=
  ∀ k < n, MatAtK D (σ .Ar) (k * M4 D) (roundA m A t k) ∧
    SimAt D (σ .Rr) (k * nR D) (roundR m ct zr A μ R t k)

section Invariant

variable {m : MPKt D κ} {ct : CTt D κ} {zr : Bits D κ} {A : Mat D} {μ : Rg D} {R : RMat D}
  {σ τ : Mem D}

theorem roundA_old (hj : j < 2 ^ t) : roundA m A (t + 1) j = roundA m A t j := by
  simp only [roundA, roundsPK, ite_eq_left hj]

theorem roundR_old (hj : j < 2 ^ t) :
    roundR m ct zr A μ R (t + 1) j = roundR m ct zr A μ R t j := by
  simp only [roundR, simRounds, ite_eq_left hj]

theorem roundA_new (ht : t < D.b) :
    roundA m A (t + 1) (2 ^ t + j) = autPK (setting D) ((setting D).idx (2 ^ t))
      (m.H (⟨t, ht⟩, 0)) (m.Aaut ⟨t, ht⟩) (roundA m A t j) := by
  simp only [roundA, roundsPK, ite_eq_right (show ¬ 2 ^ t + j < 2 ^ t by omega),
    Nat.add_sub_cancel_left, evalPub, finExt_of_lt (S := setting D) _ ht]
  rfl

theorem roundR_new (ht : t < D.b) :
    roundR m ct zr A μ R (t + 1) (2 ^ t + j) =
      autR m ct zr ⟨t, ht⟩ j μ (roundA m A t j) (roundR m ct zr A μ R t j) := by
  simp only [roundR, simRounds, ite_eq_right (show ¬ 2 ^ t + j < 2 ^ t by omega),
    Nat.add_sub_cancel_left, evalPub, evalData, simFreshOf, finExt_of_lt (S := setting D) _ ht]
  rfl

theorem Blocks.start (h : Blocks m ct zr A μ R t (2 ^ t) σ) :
    Blocks m ct zr A μ R (t + 1) (2 ^ t + 0) σ := by
  intro k hk
  rw [Nat.add_zero] at hk
  rw [roundA_old hk, roundR_old hk]
  exact h k hk

theorem Blocks.read (h : Blocks m ct zr A μ R (t + 1) (2 ^ t + j) σ) (hj : j < 2 ^ t) :
    MatAtK D (σ .Ar) (j * M4 D) (roundA m A t j) ∧
    SimAt D (σ .Rr) (j * nR D) (roundR m ct zr A μ R t j) := by
  have h' := h j (by omega)
  rw [roundA_old hj, roundR_old hj] at h'
  exact h'

theorem Blocks.extend (h : Blocks m ct zr A μ R (t + 1) (2 ^ t + j) σ) (ht : t < D.b)
    (ha : ∀ q < (2 ^ t + j) * M4 D, τ .Ar q = σ .Ar q)
    (hr : ∀ q < (2 ^ t + j) * nR D, τ .Rr q = σ .Rr q)
    (hA : MatAtK D (τ .Ar) ((2 ^ t + j) * M4 D)
      (autPK (setting D) ((setting D).idx (2 ^ t))
        (m.H (⟨t, ht⟩, 0)) (m.Aaut ⟨t, ht⟩) (roundA m A t j)))
    (hR : SimAt D (τ .Rr) ((2 ^ t + j) * nR D)
      (autR m ct zr ⟨t, ht⟩ j μ (roundA m A t j) (roundR m ct zr A μ R t j))) :
    Blocks m ct zr A μ R (t + 1) (2 ^ t + (j + 1)) τ := by
  intro k hk
  by_cases he : k = 2 ^ t + j
  · subst k
    rw [roundA_new ht, roundR_new ht]
    exact ⟨hA, hR⟩
  have hk' : k < 2 ^ t + j := by omega
  obtain ⟨h₁, h₂⟩ := h k hk'
  constructor
  · intro a c
    exact (ha _ ((Nat.add_lt_add_left (matEntry_lt a c) _).trans_le (mul_add_le_mul hk'))).trans (h₁ a c)
  · intro l c
    exact (hr _ ((pos_lt _ l c).trans_le (mul_add_le_mul hk'))).trans (h₂ l c)

end Invariant

variable {C : Consts} {F₀ : String → List ℕ} {env : String → ℕ} {σ₀ σ : Mem C.D}
  {m : MPKt C.D C.κ} {ct : CTt C.D C.κ} {zr : Bits C.D C.κ}
  {A : Mat C.D} {μ : Rg C.D} {R : RMat C.D}

set_option maxHeartbeats 1000000 in
theorem seqRoundStep (ht : env "t" = t) (hj : env "j" = j) (htb : t < C.D.b) (hj' : j < 2 ^ t)
    (hm : ListAt C.D (σ₀ .mpk) (mpkList m)) (hc : ListAt C.D (σ₀ .ct) (ctList ct))
    (hz : ZmAt C.D C.κ (σ₀ .Zm) zr) (hμ : σ₀ .mu2 0 = μ)
    (hf : Frame σ₀ σ roundWrites) (hb : Blocks m ct zr A μ R (t + 1) (2 ^ t + j) σ) :
    Seq C F₀ env [.seq (autPKSeg C), .seq (autSeg C)] σ (fun τ ↦ Frame σ₀ τ roundWrites ∧
      Blocks m ct zr A μ R (t + 1) (2 ^ t + (j + 1)) τ) := by
  obtain ⟨hA, hR⟩ := hb.read hj'
  refine Seq.cons (seqAutPK (m := m) ht hj htb hj' ?_ hA) ?_
  · rw [hf .mpk (by decide)]
    exact hm
  rintro ρ ⟨hρ, ha, hVA, hVM, hA'⟩
  have hf' : Frame σ₀ ρ roundWrites := hf.trans (hρ.weaken (by decide))
  rw [← hρ .Rr (by decide)] at hR
  refine Seq.cons (seqAut (m := m) (ct := ct) (zr := zr) (μ := μ) ht hj htb hj'
    ?_ ?_ ?_ ?_ hVA hVM hR) ?_
  · rw [hf' .mpk (by decide)]
    exact hm
  · rw [hf' .ct (by decide)]
    exact hc
  · rw [hf' .Zm (by decide)]
    exact hz
  · rw [hf' .mu2 (by decide)]
    exact hμ
  rintro τ ⟨hτ, hr, hR'⟩
  refine Seq.nil ⟨hf'.trans (hτ.weaken (by decide)), hb.extend htb ?_ ?_ ?_ hR'⟩
  · rw [hτ .Ar (by decide)]
    exact ha
  · rw [hρ .Rr (by decide)] at hr
    exact hr
  · rw [hτ .Ar (by decide)]
    exact hA'

theorem runRounds (hm : ListAt C.D (σ .mpk) (mpkList m)) (hc : ListAt C.D (σ .ct) (ctList ct))
    (hz : ZmAt C.D C.κ (σ .Zm) zr) (hμ : σ .mu2 0 = μ)
    (hA : MatAtK C.D (σ .Ar) 0 A) (hR : SimAt C.D (σ .Rr) 0 R) :
    Run C F₀ env (rounds C) σ (fun τ ↦ Frame σ τ roundWrites ∧
      Blocks m ct zr A μ R C.D.b (2 ^ C.D.b) τ) := by
  unfold rounds
  let I (t : ℕ) (τ : Mem C.D) := Frame σ τ roundWrites ∧ Blocks m ct zr A μ R t (2 ^ t) τ
  refine Run.loop I (m := C.D.b) (by intro; simIx) ⟨Frame.refl, ?_⟩ ?_
  · intro k hk
    rw [pow_zero] at hk
    obtain rfl : k = 0 := by omega
    rw [zero_mul, zero_mul]
    exact ⟨hA, hR⟩
  rintro t ht τ ⟨hτ, hb⟩
  let J (j : ℕ) (ρ : Mem C.D) :=
    Frame σ ρ roundWrites ∧ Blocks m ct zr A μ R (t + 1) (2 ^ t + j) ρ
  refine Run.mono (Run.loop J (m := 2 ^ t) (by intro; simp only [expT, Size.eval, bv_eq])
    ⟨hτ, hb.start⟩ ?_) ?_
  · rintro j hj ρ ⟨hρ, hb'⟩
    exact seqRoundStep ((bv_keep _ _ (by decide : "t" ≠ "j")).trans (bv_eq _ _ _))
      (bv_eq _ _ _) ht hj hm hc hz hμ hρ hb'
  · intro ρ hρ
    unfold I
    rw [show 2 ^ (t + 1) = 2 ^ t + 2 ^ t by rw [pow_succ, mul_two]]
    exact hρ

end AdvancedCryptography.ExpLUT.Red.Key.Sim

end
