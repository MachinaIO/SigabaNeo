import PE.ExpLUT.ReductionKeyVBody

/-!
# The matrices of the simulated trapdoor in the key circuit

Round `t` starts with `2^t` completed blocks. Pass `j` of its inner loop reads block
`j` and fills block `2^t + j`. The induction records the prefix of the new round and
the buffers that agree with the initial store.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib Matrix
open Arch Dim Arch.EncRun Oracle

/-- The invariant at the beginning of round `t`. -/
def VStage (C : Consts) (F : String → List ℕ) (σ : KB → ℕ → Rg C.D) (mpk : MPKt C.D C.κ)
    (AF : Matrix (Fin 2) (Col (setting C.D).τ) (Rg C.D))
    (Rh : SimMat (Wb C.D) (Jh C.D) (setting C.D)) (t : ℕ) (G : String → List ℕ) : Prop :=
  ∃ ht : t ≤ C.D.b, VDone C F σ (VBlocks C.D (h1Of mpk) AF Rh t ht (2 ^ t)) G

variable {C : Consts} {A : Implementation} {kA : ℕ} {a : Algorithm} {s : Store}
    {F : String → List ℕ} {σ : KB → ℕ → Rg C.D} {mpk : MPKt C.D C.κ}
    {AF : Matrix (Fin 2) (Col (setting C.D).τ) (Rg C.D)}
    {Rh : SimMat (Wb C.D) (Jh C.D) (setting C.D)}

theorem vRound_run (env : String → ℕ) (h1 : σ .one 0 = 1)
    (hm : ListAt C.D (σ .mpk) (mpkList mpk)) (t : ℕ) (ht : t < C.D.b)
    (G : String → List ℕ) (h : VStage C F σ mpk AF Rh t G) :
    ∃ H, Node.run (rcircuit C A kA a) kA HB (vRound C) (bindVar env "t" t)
        (Eg C G ++ s.prefixed ap) = pure (Eg C H ++ s.prefixed ap) ∧
      VStage C F σ mpk AF Rh (t + 1) H := by
  let I (j : ℕ) := VDone C F σ
    (VBlocks C.D (h1Of mpk) AF Rh (t + 1) ht (2 ^ t + j))
  have h0 : I 0 G := by
    obtain ⟨_, τ, hr, hu, hk, hz, hv⟩ := h
    exact ⟨τ, hr, hu, hk, hz, vBlocks_start hv⟩
  have hs : ∀ j < 2 ^ t, ∀ L, I j L →
      ∃ H, Node.run (rcircuit C A kA a) kA HB (.seq (vBody C))
          (bindVar (bindVar env "t" t) "j" j) (Eg C L ++ s.prefixed ap) =
            pure (Eg C H ++ s.prefixed ap) ∧ I (j + 1) H := by
    rintro j hj L ⟨τ, hr, hu, hk, hz, hv⟩
    have hp : 2 ^ (t + 1) ≤ 2 ^ C.D.b := Nat.pow_le_pow_right (by decide) ht
    rw [pow_succ] at hp
    have hj' : j < (setting C.D).E.W := by rw [setting_W]; omega
    have hd : 2 ^ t + j < 2 ^ C.D.b := by omega
    have hτ1 : τ .one 0 = 1 := by rw [hk _ (by decide), h1]
    have hτm : ListAt C.D (τ .mpk) (mpkList mpk) := by rw [hk _ (by decide)]; exact hm
    obtain ⟨H, he, ρ, hr', hu', hk', hz', hkeep, hnew⟩ :=
      vBody_run (A := A) (kA := kA) (a := a) (s := s) env ⟨t, ht⟩ ⟨j, hj'⟩ hd
        hr hτ1 hτm hz (vBlocks_source hj hv)
    exact ⟨H, he, ρ, hr', hu.trans hu', fun b hb ↦ (hk' b hb).trans (hk b hb), hz',
      vBlocks_append hj' hv hkeep hnew⟩
  obtain ⟨H, he, hdone⟩ := v_loop (C := C) (A := A) (kA := kA) (a := a) (s := s)
    (env := bindVar env "t" t) (v := "j") (sz := .pow2 (.var "t")) (body := .seq (vBody C))
    (I := I) (n := 2 ^ t) (by simp only [Size.eval, bindVar, ite_true]) h0 hs
  refine ⟨H, he, ht, ?_⟩
  rw [show 2 ^ (t + 1) = 2 ^ t + 2 ^ t by rw [pow_succ, Nat.mul_two]]
  exact hdone

theorem vSeg_run (env : String → ℕ) (hr : KRep C F σ)
    (hm : ListAt C.D (σ .mpk) (mpkList mpk)) (h1 : σ .one 0 = 1)
    (hR : SimAt C.D (σ .R) 0 Rh) (hv : ZeroAt C.D (σ .Vr) (KB.Vr.len C.D C.κ))
    (hz : ZeroAt C.D (σ .Gt) (KB.Gt.len C.D C.κ)) :
    KEx C A kA a s (vSeg C) env F (VStage C F σ mpk AF Rh C.D.b) := by
  rw [vSeg_eq]
  refine vInit_run hr h1 hR hv hz ?_
  rintro G ⟨τ, hr', hu, hk, hz', hv'⟩
  have h0 : VStage C F σ mpk AF Rh 0 G :=
    ⟨Nat.zero_le _, τ, hr', hu, hk, hz', vBlocks_zero hv'⟩
  refine kx_node (I := VStage C F σ mpk AF Rh C.D.b) ?_ fun _ h ↦ kx_nil h
  exact v_loop (I := VStage C F σ mpk AF Rh) (by sze) h0 (vRound_run env h1 hm)

/-- The next three nodes of `keyMid` produce all the `vRounds` blocks, preserve the
buffer bounds and leave every buffer outside `vW` unchanged. -/
theorem vLoopSpec : VLoopSpec := by
  intro C A kA a s env F σ mpk Rh AF _ hf hr hm h1 hR hv hz
  obtain ⟨G, he, _, τ, hr', hu, hk, _, hb⟩ :=
    vSeg_run (A := A) (kA := kA) (a := a) (s := s) (AF := AF) env hr hm h1 hR hv hz
  exact ⟨G, τ, he, krep_fits hf hr' hu, hr', krep_except hr hr' hu hk, hb⟩

end AdvancedCryptography.ExpLUT.Red.Key
