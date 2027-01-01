import PE.ExpLUT.ReductionOracleSelMidDetC

/-!
# The middle of `sel`: the automorphism loop

The loop over the bits `t < b` of the automorphism index (`phaseD`): the rows `A^{aut}_t` of `A`
and `c^{aut}_t` of `ct₀`, from the odd helper rows `H_{2t+1}`, `h_{2t+1}`. One pass is
`bodyD_run`, with the facts `DF`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo.Encode

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib Arch Dim Arch.EncRun

section Vals

variable (D : Dims) (t : ℕ) (σ : SB → ℕ → Rg D)

/-- The automorphism of pass `t`. -/
def sgA (x : Rg D) : Rg D := sigmaE D.N D.K (2 ^ D.b) (expOf (2 ^ D.b) (2 ^ t) 0) x

/-- The offset of the helper row `H_{2t+1}` in `mpk2`. -/
abbrev oD1 : ℕ := oH D + M4 D + t * (2 * M4 D)

/-- The offset of the helper row `h_{2t+1}` in `ct2`. -/
abbrev oD2 : ℕ := ch D + C2 D + t * (2 * C2 D)

/-- The pair `[σ(H₀) ; σ(H₁) − σ(h)]` of pass `t`. -/
def GcV (r : ℕ) : Rg D :=
  if r < C2 D then sgA D t (σ .mpk2 (oD1 D t + r))
  else sgA D t (σ .mpk2 (oD1 D t + r)) - sgA D t (σ .ct2 (oD2 D t + (r - C2 D)))

/-- Its decomposition. -/
def VDV (q : ℕ) : Rg D := giF D (C2 D) (GcV D t σ) q

end Vals

/-- The buffers one pass of the automorphism loop writes. -/
def wD : SB → Bool
  | .mpk2 | .ct2 | .Gc | .g2 | .VA | .big | .big2 => true
  | _ => false

/-- **The facts of one pass** `t` of the automorphism loop, from `σ` to `σ'`. -/
structure DF (D : Dims) (κ t : ℕ) (σ σ' : SB → ℕ → Rg D) : Prop where
  keep : ∀ b, wD b = false → σ' b = σ b
  mfr : ∀ r, (r < oAaut D κ + t * AD D ∨ oAaut D κ + t * AD D + AD D ≤ r) →
    σ' .mpk2 r = σ .mpk2 r
  cfr : ∀ r, (r < cca D + t * CD D ∨ cca D + t * CD D + CD D ≤ r) → σ' .ct2 r = σ .ct2 r
  m0 : ∀ q < CD D, σ' .mpk2 (oAaut D κ + t * AD D + q) =
    sgA D t (σ .hs0 (oAu D κ + t * CD D + q)) + sgF D (VDV D t σ) (σ .e10) q
  m1 : ∀ q < CD D, σ' .mpk2 (oAaut D κ + t * AD D + CD D + q) =
    sgA D t (σ .hs1 (oAu D κ + t * CD D + q)) + sgF D (VDV D t σ) (σ .e01) q
  ca : ∀ q < CD D, σ' .ct2 (cca D + t * CD D + q) =
    sgA D t (σ .hbz (oAu D κ + t * CD D + q)) + σ .ct2 (cca D + t * CD D + q)

section Transfer

variable {D : Dims} {t : ℕ} {σ τ : SB → ℕ → Rg D}

theorem GcV_congr (h1 : ∀ r < M4 D, σ .mpk2 (oD1 D t + r) = τ .mpk2 (oD1 D t + r))
    (h2 : ∀ r < C2 D, σ .ct2 (oD2 D t + r) = τ .ct2 (oD2 D t + r)) :
    ∀ r < 2 * C2 D, GcV D t σ r = GcV D t τ r := by
  intro r hr
  simp only [GcV]
  split_ifs with h
  · rw [h1 r (by simp only [M4, C2] at *; omega)]
  · rw [h1 r (by simp only [M4, C2] at *; omega), h2 _ (by omega)]

theorem sgVDV_congr (hK : 0 < D.K) (e : SB) (he : σ e = τ e)
    (h1 : ∀ r < M4 D, σ .mpk2 (oD1 D t + r) = τ .mpk2 (oD1 D t + r))
    (h2 : ∀ r < C2 D, σ .ct2 (oD2 D t + r) = τ .ct2 (oD2 D t + r)) :
    ∀ q < CD D, sgF D (VDV D t σ) (σ e) q = sgF D (VDV D t τ) (τ e) q := by
  intro q hq
  have : q / (2 * D.K) < G4 D :=
    (Nat.div_lt_iff_lt_mul (by omega)).2 (by simp only [CD, G4] at hq ⊢; nlinarith)
  simp only [sgF, VDV, giF]
  rw [GcV_congr h1 h2 _ (giF_idx hK this), he]

end Transfer

/-- **The facts after `n` passes** of the automorphism loop, from `σ` to `σ'`. -/
structure PDt (D : Dims) (κ n : ℕ) (σ σ' : SB → ℕ → Rg D) : Prop where
  keep : ∀ b, wD b = false → σ' b = σ b
  mfr : ∀ r, (r < oAaut D κ ∨ oAaut D κ + n * AD D ≤ r) → σ' .mpk2 r = σ .mpk2 r
  cfr : ∀ r, (r < cca D ∨ cca D + n * CD D ≤ r) → σ' .ct2 r = σ .ct2 r
  m0 : ∀ t < n, ∀ q < CD D, σ' .mpk2 (oAaut D κ + t * AD D + q) =
    sgA D t (σ .hs0 (oAu D κ + t * CD D + q)) + sgF D (VDV D t σ) (σ .e10) q
  m1 : ∀ t < n, ∀ q < CD D, σ' .mpk2 (oAaut D κ + t * AD D + CD D + q) =
    sgA D t (σ .hs1 (oAu D κ + t * CD D + q)) + sgF D (VDV D t σ) (σ .e01) q
  ca : ∀ t < n, ∀ q < CD D, σ' .ct2 (cca D + t * CD D + q) =
    sgA D t (σ .hbz (oAu D κ + t * CD D + q)) + σ .ct2 (cca D + t * CD D + q)

theorem pdt_zero (D : Dims) (κ : ℕ) (σ : SB → ℕ → Rg D) : PDt D κ 0 σ σ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem pdt_step {D : Dims} {κ t : ℕ} {σ σt σ' : SB → ℕ → Rg D} (hK : 0 < D.K) (ht : t < D.b)
    (hP : PDt D κ t σ σt) (hC : DF D κ t σt σ') : PDt D κ (t + 1) σ σ' := by
  have ht1 := mul_add_le_mul (n := 2 * M4 D) ht
  have ht1' := mul_add_le_mul (n := 2 * C2 D) ht
  have ht2 := mul_add_le_mul (n := CD D) ht
  have ht3 := mul_add_le_mul (n := AD D) ht
  have k0 := hP.keep .hs0 rfl
  have k1 := hP.keep .hs1 rfl
  have kz := hP.keep .hbz rfl
  have e0 := hP.keep .e10 rfl
  have e1 := hP.keep .e01 rfl
  have hH : ∀ r < M4 D, σt .mpk2 (oD1 D t + r) = σ .mpk2 (oD1 D t + r) :=
    fun r hr => hP.mfr _ (Or.inl (by unfold oD1; lor))
  have hh : ∀ r < C2 D, σt .ct2 (oD2 D t + r) = σ .ct2 (oD2 D t + r) :=
    fun r hr => hP.cfr _ (Or.inl (by unfold oD2; lor))
  refine ⟨fun b hb => by rw [hC.keep b hb, hP.keep b hb], ?_, ?_, ?_, ?_, ?_⟩
  · intro r h1
    rw [hC.mfr r (by lor), hP.mfr r (by lor)]
  · intro r h1
    rw [hC.cfr r (by lor), hP.cfr r (by lor)]
  · intro t' ht' q hq
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with ht' | rfl
    · have := mul_add_lt_mul (n := AD D) ht' (show q < AD D by lor)
      rw [hC.mfr _ (Or.inl (by lor)), hP.m0 t' ht' q hq]
    · rw [hC.m0 q hq, k0, sgVDV_congr hK .e10 e0 hH hh q hq]
  · intro t' ht' q hq
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with ht' | rfl
    · have := mul_add_lt_mul (n := AD D) ht' (show CD D + q < AD D by lor)
      rw [hC.mfr _ (Or.inl (by lor)), hP.m1 t' ht' q hq]
    · rw [hC.m1 q hq, k1, sgVDV_congr hK .e01 e1 hH hh q hq]
  · intro t' ht' q hq
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with ht' | rfl
    · have := mul_add_lt_mul (n := CD D) ht' hq
      rw [hC.cfr _ (Or.inl (by lor)), hP.ca t' ht' q hq]
    · rw [hC.ca q hq, kz, hP.cfr _ (Or.inr (by lor))]

variable {C : Consts}

/-- The body of the automorphism loop. -/
def bodyDn (C : Consts) : List Node := [
  .call ⟨Aut, Aut.tm⟩ [oc C "M4", oc C "N", oc C "K", oc C "W", .pow2 (.var "t"), .const 0]
    [rt .mpk2 (.mul (.add (oc C "oH") (oc C "M4")) (oc C "N")) "t"
      (.mul (.mul (.const 2) (oc C "M4")) (oc C "N"))] [rf .Gc],
  .call ⟨Aut, Aut.tm⟩ [oc C "C2", oc C "N", oc C "K", oc C "W", .pow2 (.var "t"), .const 0]
    [rt .ct2 (.mul (.add (oc C "ch") (oc C "C2")) (oc C "N")) "t"
      (.mul (.mul (.const 2) (oc C "C2")) (oc C "N"))] [rf .g2],
  .call ⟨RSub, RSub.tm⟩ [oc C "C2", oc C "N", oc C "K"]
    [ri .Gc (.mul (oc C "C2") (oc C "N")), rf .g2] [ri .Gc (.mul (oc C "C2") (oc C "N"))],
  .call ⟨GInvT, GInvT.tm⟩ [oc C "C2", oc C "N", oc C "K"] [rf .Gc] [rf .VA],
  .call ⟨Aut, Aut.tm⟩ [oc C "CD", oc C "N", oc C "K", oc C "W", .pow2 (.var "t"), .const 0]
    [rt .hs0 (.mul (oc C "oAu") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N"))] [rf .big],
  .call ⟨ScaleG, ScaleG.tm⟩ [oc C "G4", oc C "N", oc C "K"] [rf .VA, rf .e10] [rf .big2],
  .call ⟨RAdd, RAdd.tm⟩ [oc C "CD", oc C "N", oc C "K"] [rf .big, rf .big2]
    [rt .mpk2 (.mul (oc C "oAaut") (oc C "N")) "t" (.mul (oc C "AD") (oc C "N"))],
  .call ⟨Aut, Aut.tm⟩ [oc C "CD", oc C "N", oc C "K", oc C "W", .pow2 (.var "t"), .const 0]
    [rt .hs1 (.mul (oc C "oAu") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N"))] [rf .big],
  .call ⟨ScaleG, ScaleG.tm⟩ [oc C "G4", oc C "N", oc C "K"] [rf .VA, rf .e01] [rf .big2],
  .call ⟨RAdd, RAdd.tm⟩ [oc C "CD", oc C "N", oc C "K"] [rf .big, rf .big2]
    [rt .mpk2 (.mul (.add (oc C "oAaut") (oc C "CD")) (oc C "N")) "t" (.mul (oc C "AD") (oc C "N"))],
  .call ⟨Aut, Aut.tm⟩ [oc C "CD", oc C "N", oc C "K", oc C "W", .pow2 (.var "t"), .const 0]
    [rt .hbz (.mul (oc C "oAu") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N"))] [rf .big],
  .call ⟨RAdd, RAdd.tm⟩ [oc C "CD", oc C "N", oc C "K"]
    [rf .big, rt .ct2 (.mul (oc C "cca") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N"))]
    [rt .ct2 (.mul (oc C "cca") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N"))]]

variable (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)

macro "pst" : tactic => `(tactic| simp only [List.map_cons, List.map_nil, Size.eval, oe_N, oe_K,
  oe_C2, oe_M4, oe_CD, oe_G4, oe_W, bindVar, ite_true, eq_self_iff_true, if_true])

/-- **One pass** `t` of the automorphism loop. -/
theorem bodyD_run (env : String → ℕ) {t : ℕ} (ht : t < C.D.b) {F : String → List ℕ}
    {σ : SB → ℕ → Rg C.D} (hrep : SRep C F σ) :
    ∃ F', Node.run (rcircuit C A kA a) kA HB (.seq (bodyDn C)) (bindVar env "t" t)
        (Eg C F ++ s.prefixed ap) = pure (Eg C F' ++ s.prefixed ap) ∧
      ∃ σ', SRep C F' σ' ∧ DF C.D C.κ t σ σ' ∧
        ∀ x, (∀ b : SB, b.name ≠ x) → F' x = F x := by
  have hK := C.D.K_pos
  have ht1 := mul_add_le_mul (n := 2 * M4 C.D) ht
  have ht1' := mul_add_le_mul (n := 2 * C2 C.D) ht
  have ht2 := mul_add_le_mul (n := CD C.D) ht
  have ht3 := mul_add_le_mul (n := AD C.D) ht
  have pm : ([oc C "M4", oc C "N", oc C "K", oc C "W", .pow2 (.var "t"), .const 0] : List Size).map
      (·.eval kA (bindVar env "t" t)) = [M4 C.D, C.D.N, C.D.K, 2 ^ C.D.b, 2 ^ t, 0] := by pst
  have pc2 : ([oc C "C2", oc C "N", oc C "K", oc C "W", .pow2 (.var "t"), .const 0] : List Size).map
      (·.eval kA (bindVar env "t" t)) = [C2 C.D, C.D.N, C.D.K, 2 ^ C.D.b, 2 ^ t, 0] := by pst
  have pcd : ([oc C "CD", oc C "N", oc C "K", oc C "W", .pow2 (.var "t"), .const 0] : List Size).map
      (·.eval kA (bindVar env "t" t)) = [CD C.D, C.D.N, C.D.K, 2 ^ C.D.b, 2 ^ t, 0] := by pst
  have pc : ([oc C "C2", oc C "N", oc C "K"] : List Size).map (·.eval kA (bindVar env "t" t)) =
      [C2 C.D, C.D.N, C.D.K] := by pse
  have pg : ([oc C "G4", oc C "N", oc C "K"] : List Size).map (·.eval kA (bindVar env "t" t)) =
      [G4 C.D, C.D.N, C.D.K] := by pse
  have pd : ([oc C "CD", oc C "N", oc C "K"] : List Size).map (·.eval kA (bindVar env "t" t)) =
      [CD C.D, C.D.N, C.D.K] := by pse
  have K0 : ∀ b, wD b = false → σ b = σ b := fun _ _ => rfl
  refine sx_seq (sx_outg (so_Aut (b0 := .mpk2) (bo := .Gc) (o0 := oD1 C.D t) (oo := 0)
    (fun r => σ .mpk2 (oD1 C.D t + r)) hrep pm (by ixe) (by unfold oD1; lor) (by ixe) (by bnd)
    (fun _ _ => rfl)) fun F1 σ1 hσ1 r1 u1 => ?_)
  have K1 := kst hσ1 rfl K0
  refine sx_outg (so_Aut (b0 := .ct2) (bo := .g2) (o0 := oD2 C.D t) (oo := 0)
    (fun r => σ .ct2 (oD2 C.D t + r)) r1 pc2 (by ixe) (by unfold oD2; lor) (by ixe) (by bnd)
    (fun r _ => by rw [hσ1, Function.update_of_ne (by decide)])) fun F2 σ2 hσ2 r2 u2 => ?_
  have K2 := kst hσ2 rfl K1
  refine sx_outg (so_RSub (b0 := .Gc) (b1 := .g2) (bo := .Gc) (o0 := C2 C.D) (o1 := 0)
    (oo := C2 C.D) (fun r => sgA C.D t (σ .mpk2 (oD1 C.D t + (C2 C.D + r))))
    (fun r => sgA C.D t (σ .ct2 (oD2 C.D t + r))) r2 pc (by ixe) (by bnd) (by ixe) (by bnd)
    (by ixe) (by bnd)
    (fun r hr => by
      rw [hσ2, Function.update_of_ne (by decide), hσ1, Function.update_self, upd_all _ _ _ (by lom)]; rfl)
    (fun r hr => by rw [Nat.zero_add, hσ2, Function.update_self, upd_all _ _ _ hr]; rfl))
    fun F3 σ3 hσ3 r3 u3 => ?_
  have K3 := kst hσ3 rfl K2
  have hgc : ∀ r < 2 * C2 C.D, σ3 .Gc (0 + r) = GcV C.D t σ r := by
    intro r hr
    rw [Nat.zero_add, hσ3, Function.update_self]
    by_cases h : r < C2 C.D
    · rw [upd_out _ _ (Or.inl h), hσ2, Function.update_of_ne (by decide), hσ1,
        Function.update_self, upd_all _ _ _ (by lom), GcV, if_pos h]; rfl
    · rw [upd_at (by omega) (by omega), GcV, if_neg h, Nat.add_sub_cancel' (by omega)]
  refine sx_outg (so_GInvT (b0 := .Gc) (bo := .VA) (o0 := 0) (oo := 0) (n := C2 C.D)
    (GcV C.D t σ) r3 pc (by ixe) (by bnd) (by ixe) (by lor) hgc) fun F4 σ4 hσ4 r4 u4 => ?_
  have K4 := kst hσ4 rfl K3
  have hva : ∀ r < G4 C.D, σ4 .VA (0 + r) = VDV C.D t σ r := fun r hr => by
    rw [Nat.zero_add, hσ4, Function.update_self, upd_all _ _ _ (by lor)]; rfl
  refine sx_outg (so_Aut (b0 := .hs0) (bo := .big) (o0 := oAu C.D C.κ + t * CD C.D) (oo := 0)
    (fun r => σ .hs0 (oAu C.D C.κ + t * CD C.D + r)) r4 pcd (by ixe) (by bnd) (by ixe) (by bnd)
    (fun r _ => by rw [K4 .hs0 rfl])) fun F5 σ5 hσ5 r5 u5 => ?_
  have K5 := kst hσ5 rfl K4
  refine sx_outg (so_ScaleG (b0 := .VA) (b1 := .e10) (bo := .big2) (o0 := 0) (o1 := 0) (oo := 0)
    (mm := G4 C.D) (VDV C.D t σ) (σ .e10) r5 pg (by ixe) (by bnd) (by ixe) (by lor)
    (by ixe) (by lor)
    (fun r hr => by rw [hσ5, Function.update_of_ne (by decide)]; exact hva r hr)
    (fun r _ => by rw [Nat.zero_add, K5 .e10 rfl])) fun F6 σ6 hσ6 r6 u6 => ?_
  have K6 := kst hσ6 rfl K5
  refine sx_outg (so_RAdd (b0 := .big) (b1 := .big2) (bo := .mpk2) (o0 := 0) (o1 := 0)
    (oo := oAaut C.D C.κ + t * AD C.D)
    (fun r => sgA C.D t (σ .hs0 (oAu C.D C.κ + t * CD C.D + r))) (sgF C.D (VDV C.D t σ) (σ .e10))
    r6 pd (by ixe) (by bnd) (by ixe) (by lor) (by ixe) (by lor)
    (fun r hr => by
      rw [Nat.zero_add, hσ6, Function.update_of_ne (by decide), hσ5, Function.update_self,
        upd_all _ _ _ hr]; rfl)
    (fun r hr => by rw [Nat.zero_add, hσ6, Function.update_self, upd_all _ _ _ (by lor)]; rfl))
    fun F7 σ7 hσ7 r7 u7 => ?_
  have K7 := kst hσ7 rfl K6
  refine sx_outg (so_Aut (b0 := .hs1) (bo := .big) (o0 := oAu C.D C.κ + t * CD C.D) (oo := 0)
    (fun r => σ .hs1 (oAu C.D C.κ + t * CD C.D + r)) r7 pcd (by ixe) (by bnd) (by ixe) (by bnd)
    (fun r _ => by rw [K7 .hs1 rfl])) fun F8 σ8 hσ8 r8 u8 => ?_
  have K8 := kst hσ8 rfl K7
  refine sx_outg (so_ScaleG (b0 := .VA) (b1 := .e01) (bo := .big2) (o0 := 0) (o1 := 0) (oo := 0)
    (mm := G4 C.D) (VDV C.D t σ) (σ .e01) r8 pg (by ixe) (by bnd) (by ixe) (by lor)
    (by ixe) (by lor)
    (fun r hr => by
      rw [hσ8, Function.update_of_ne (by decide), hσ7, Function.update_of_ne (by decide), hσ6,
        Function.update_of_ne (by decide), hσ5, Function.update_of_ne (by decide)]
      exact hva r hr)
    (fun r _ => by rw [Nat.zero_add, K8 .e01 rfl])) fun F9 σ9 hσ9 r9 u9 => ?_
  have K9 := kst hσ9 rfl K8
  refine sx_outg (so_RAdd (b0 := .big) (b1 := .big2) (bo := .mpk2) (o0 := 0) (o1 := 0)
    (oo := oAaut C.D C.κ + t * AD C.D + CD C.D)
    (fun r => sgA C.D t (σ .hs1 (oAu C.D C.κ + t * CD C.D + r))) (sgF C.D (VDV C.D t σ) (σ .e01))
    r9 pd (by ixe) (by bnd) (by ixe) (by lor) (by ixe) (by lor)
    (fun r hr => by
      rw [Nat.zero_add, hσ9, Function.update_of_ne (by decide), hσ8, Function.update_self,
        upd_all _ _ _ hr]; rfl)
    (fun r hr => by rw [Nat.zero_add, hσ9, Function.update_self, upd_all _ _ _ (by lor)]; rfl))
    fun F10 σ10 hσ10 r10 u10 => ?_
  have K10 := kst hσ10 rfl K9
  refine sx_outg (so_Aut (b0 := .hbz) (bo := .big) (o0 := oAu C.D C.κ + t * CD C.D) (oo := 0)
    (fun r => σ .hbz (oAu C.D C.κ + t * CD C.D + r)) r10 pcd (by ixe) (by bnd) (by ixe) (by bnd)
    (fun r _ => by rw [K10 .hbz rfl])) fun F11 σ11 hσ11 r11 u11 => ?_
  have K11 := kst hσ11 rfl K10
  have c11 : σ11 .ct2 = σ .ct2 := by
    rw [hσ11, Function.update_of_ne (by decide), hσ10, Function.update_of_ne (by decide), hσ9,
      Function.update_of_ne (by decide), hσ8, Function.update_of_ne (by decide), hσ7,
      Function.update_of_ne (by decide), hσ6, Function.update_of_ne (by decide), hσ5,
      Function.update_of_ne (by decide), hσ4, Function.update_of_ne (by decide), hσ3,
      Function.update_of_ne (by decide), hσ2, Function.update_of_ne (by decide), hσ1,
      Function.update_of_ne (by decide)]
  refine sx_outg (so_RAdd (b0 := .big) (b1 := .ct2) (bo := .ct2) (o0 := 0)
    (o1 := cca C.D + t * CD C.D) (oo := cca C.D + t * CD C.D)
    (fun r => sgA C.D t (σ .hbz (oAu C.D C.κ + t * CD C.D + r)))
    (fun r => σ .ct2 (cca C.D + t * CD C.D + r)) r11 pd (by ixe) (by bnd) (by ixe) (by bnd)
    (by ixe) (by bnd)
    (fun r hr => by rw [Nat.zero_add, hσ11, Function.update_self, upd_all _ _ _ hr]; rfl)
    (fun r _ => by rw [c11])) fun F12 σ12 hσ12 r12 u12 =>
      sx_nil ⟨σ12, r12, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact kst hσ12 rfl K11
  · intro r hr
    rw [hσ12, Function.update_of_ne (by decide), hσ11, Function.update_of_ne (by decide), hσ10,
      Function.update_self, upd_out _ _ (by lor), hσ9, Function.update_of_ne (by decide), hσ8,
      Function.update_of_ne (by decide), hσ7, Function.update_self, upd_out _ _ (by lor), hσ6,
      Function.update_of_ne (by decide), hσ5, Function.update_of_ne (by decide), hσ4,
      Function.update_of_ne (by decide), hσ3, Function.update_of_ne (by decide), hσ2,
      Function.update_of_ne (by decide), hσ1, Function.update_of_ne (by decide)]
  · intro r hr
    rw [hσ12, Function.update_self, upd_out _ _ hr, c11]
  · intro q hq
    rw [hσ12, Function.update_of_ne (by decide), hσ11, Function.update_of_ne (by decide), hσ10,
      Function.update_self, upd_out _ _ (by lor), hσ9, Function.update_of_ne (by decide), hσ8,
      Function.update_of_ne (by decide), hσ7, Function.update_self, upd_in _ _ hq]
  · intro q hq
    rw [hσ12, Function.update_of_ne (by decide), hσ11, Function.update_of_ne (by decide), hσ10,
      Function.update_self, upd_in _ _ hq]
  · intro q hq
    rw [hσ12, Function.update_self, upd_in _ _ hq]
  · intro x hx
    rw [u12 x hx, u11 x hx, u10 x hx, u9 x hx, u8 x hx, u7 x hx, u6 x hx, u5 x hx, u4 x hx,
      u3 x hx, u2 x hx, u1 x hx]

/-- **Phase D**: the automorphism loop, with the facts `PDt … b`. -/
theorem phaseD (env : String → ℕ) {F : String → List ℕ} {σ : SB → ℕ → Rg C.D}
    (hrep : SRep C F σ) {ns : List Node} {Q : (String → List ℕ) → Prop}
    (k : ∀ F' σ', SRep C F' σ' → PDt C.D C.κ C.D.b σ σ' →
      (∀ x, (∀ b : SB, b.name ≠ x) → F' x = F x) → SEx C A kA a s ns env F' Q) :
    SEx C A kA a s (.loop "t" (oc C "b") (.seq (bodyDn C)) :: ns) env F Q := by
  let I : ℕ → (String → List ℕ) → Prop := fun n F' => ∃ σ', SRep C F' σ' ∧
    PDt C.D C.κ n σ σ' ∧ (∀ x, (∀ b : SB, b.name ≠ x) → F' x = F x)
  refine sx_node (I := I C.D.b) ?_ fun F' ⟨σ', r', hP, u'⟩ => k F' σ' r' hP u'
  have := sx_loop (C := C) (A := A) (kA := kA) (a := a) (s := s) (i := "t") (sz := oc C "b")
    (body := .seq (bodyDn C)) (env := env) (I := I) (F := F)
    ⟨σ, hrep, pdt_zero _ _ _, fun _ _ => rfl⟩ ?_
  · simpa only [Size.eval, oe_b] using this
  intro t ht F1 ⟨σ1, r1, hP, u1⟩
  simp only [Size.eval, oe_b] at ht
  obtain ⟨F2, hrun, σ2, r2, hC, u2⟩ := bodyD_run A kA a s env ht r1
  exact ⟨F2, hrun, σ2, r2, pdt_step C.D.K_pos ht hP hC, fun x hx => by rw [u2 x hx, u1 x hx]⟩

end AdvancedCryptography.ExpLUT.Red.Oracle

end
