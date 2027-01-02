import PE.ExpLUT.ReductionOracleSelMidDetA

/-!
# The middle of `sel`: the attribute loop

The loop over the attribute bytes `t < κ` (`phaseC`): the rows `a_t`, `c_t` of `A` and `ct₀`,
their gadget decomposition `V_t`, and the rows `A^{in}_t`, `c^{in}_t`. One pass is `bodyC_run`,
with the facts `CF`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo.Encode

open SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib Arch Dim Arch.EncRun

/-! ### The values -/

/-- The output of `ScaleG`. -/
def sgF (D : Dims) (f0 f1 : ℕ → Rg D) (q : ℕ) : Rg D :=
  f0 (q / (2 * D.K)) * f1 (q % (2 * D.K) / D.K) * gad D.N D.K (q % D.K)

/-- The output of `GInvT` with `n` rows. -/
def giF (D : Dims) (n : ℕ) (f0 : ℕ → Rg D) (q : ℕ) : Rg D :=
  binaryDigit (f0 (q % (2 * D.K) / D.K * n + q / (2 * D.K))) (q % D.K)

section Vals

variable (D : Dims) (κ Sw v t : ℕ) (σ : SB → ℕ → Rg D)

/-- The row `a_t` of `A`. -/
def aV (q : ℕ) : Rg D := σ .hs0 (t * C2 D + q) + sgF D (monoF D Sw v) (σ .e10) q

/-- The row `c_t` of `ct₀`. -/
def cV (q : ℕ) : Rg D :=
  σ .hs1 (t * C2 D + q) - σ .hbz (t * C2 D + q) + σ .ct2 (ccb D + t * C2 D + q) +
    sgF D (monoF D Sw v) (σ .e01) q

/-- The pair `[a_t ; c_t]`. -/
def CmV (r : ℕ) : Rg D := if r < C2 D then aV D Sw v t σ r else cV D Sw v t σ (r - C2 D)

/-- Its decomposition `V_t`. -/
def VAV (q : ℕ) : Rg D := giF D (C2 D) (CmV D Sw v t σ) q

end Vals

/-- The buffers one pass of the attribute loop writes. -/
def wC : SB → Bool
  | .mpk2 | .ct2 | .r1 | .g2 | .g3 | .cb | .Cm | .VA | .big2 => true
  | _ => false

theorem kst {D : Dims} {w : SB → Bool} {σ σp σn : SB → ℕ → Rg D} {bo : SB} {g : ℕ → Rg D}
    (hn : σn = Function.update σp bo g) (hw : w bo = true)
    (K : ∀ b, w b = false → σp b = σ b) : ∀ b, w b = false → σn b = σ b := by
  intro b hb
  have hne : b ≠ bo := fun h => by rw [h, hw] at hb; exact Bool.noConfusion hb
  rw [hn, Function.update_of_ne hne, K b hb]

/-- **The facts of one pass** `t` of the attribute loop, from `σ` to `σ'`. -/
structure CF (D : Dims) (κ Sw v t : ℕ) (σ σ' : SB → ℕ → Rg D) : Prop where
  keep : ∀ b, wC b = false → σ' b = σ b
  mfr : ∀ r, (r < oa D + t * C2 D ∨ oa D + t * C2 D + C2 D ≤ r) →
    (r < oAin D κ + t * AD D ∨ oAin D κ + t * AD D + AD D ≤ r) → σ' .mpk2 r = σ .mpk2 r
  cfr : ∀ r, (r < ccb D + t * C2 D ∨ ccb D + t * C2 D + C2 D ≤ r) →
    (r < cci D κ + t * CD D ∨ cci D κ + t * CD D + CD D ≤ r) → σ' .ct2 r = σ .ct2 r
  ma : ∀ q < C2 D, σ' .mpk2 (oa D + t * C2 D + q) = aV D Sw v t σ q
  cb : ∀ q < C2 D, σ' .ct2 (ccb D + t * C2 D + q) = cV D Sw v t σ q
  mi0 : ∀ q < CD D, σ' .mpk2 (oAin D κ + t * AD D + q) =
    σ .hs0 (oIn D κ + t * CD D + q) + sgF D (VAV D Sw v t σ) (σ .e10) q
  mi1 : ∀ q < CD D, σ' .mpk2 (oAin D κ + t * AD D + CD D + q) =
    σ .hs1 (oIn D κ + t * CD D + q) + sgF D (VAV D Sw v t σ) (σ .e01) q
  ci : ∀ q < CD D, σ' .ct2 (cci D κ + t * CD D + q) =
    σ .hbz (oIn D κ + t * CD D + q) + σ .ct2 (cci D κ + t * CD D + q)

macro "lor" : tactic => `(tactic| (simp only [SB.len, P, od, oAaut, oAin, oA0, oa, oH, Cc, ccm,
  cc0, cci, ccb, cca, ch, nP, oAu, oIn, oR0, BC, J2, C2, M4, CD, AD, G4] at *; ring_nf at *; omega))

/-! ### Transfer of the values -/

section Transfer

variable {D : Dims} {Sw v t : ℕ} {σ τ : SB → ℕ → Rg D}

theorem aV_congr (h1 : σ .hs0 = τ .hs0) (h2 : σ .e10 = τ .e10) :
    aV D Sw v t σ = aV D Sw v t τ := by
  funext q; simp only [aV, h1, h2]

theorem cV_congr (h1 : σ .hs1 = τ .hs1) (h2 : σ .hbz = τ .hbz) (h3 : σ .e01 = τ .e01)
    (h4 : ∀ q < C2 D, σ .ct2 (ccb D + t * C2 D + q) = τ .ct2 (ccb D + t * C2 D + q)) :
    ∀ q < C2 D, cV D Sw v t σ q = cV D Sw v t τ q := by
  intro q hq; simp only [cV, h1, h2, h3, h4 q hq]

theorem CmV_congr (h0 : σ .hs0 = τ .hs0) (h1 : σ .hs1 = τ .hs1) (h2 : σ .hbz = τ .hbz)
    (h3 : σ .e01 = τ .e01) (h5 : σ .e10 = τ .e10)
    (h4 : ∀ q < C2 D, σ .ct2 (ccb D + t * C2 D + q) = τ .ct2 (ccb D + t * C2 D + q)) :
    ∀ r < 2 * C2 D, CmV D Sw v t σ r = CmV D Sw v t τ r := by
  intro r hr
  simp only [CmV]
  split_ifs with h
  · rw [aV_congr h0 h5]
  · exact cV_congr h1 h2 h3 h4 _ (by omega)

theorem giF_idx {q : ℕ} (hK : 0 < D.K) (hq : q < G4 D) :
    q % (2 * D.K) / D.K * C2 D + q / (2 * D.K) < 2 * C2 D := by
  have h1 : q % (2 * D.K) / D.K < 2 :=
    (Nat.div_lt_iff_lt_mul hK).2 (by have := Nat.mod_lt q (show 0 < 2 * D.K by omega); linarith)
  have h2 : q / (2 * D.K) < 2 * D.K :=
    (Nat.div_lt_iff_lt_mul (by omega)).2 (by simp only [G4] at hq; nlinarith)
  simp only [C2]
  interval_cases (q % (2 * D.K) / D.K) <;> omega

theorem VAV_congr (hK : 0 < D.K) (h0 : σ .hs0 = τ .hs0) (h1 : σ .hs1 = τ .hs1)
    (h2 : σ .hbz = τ .hbz) (h3 : σ .e01 = τ .e01) (h5 : σ .e10 = τ .e10)
    (h4 : ∀ q < C2 D, σ .ct2 (ccb D + t * C2 D + q) = τ .ct2 (ccb D + t * C2 D + q)) :
    ∀ q < G4 D, VAV D Sw v t σ q = VAV D Sw v t τ q := by
  intro q hq
  simp only [VAV, giF]
  rw [CmV_congr h0 h1 h2 h3 h5 h4 _ (giF_idx hK hq)]

theorem sgVAV_congr (hK : 0 < D.K) (e : SB) (h0 : σ .hs0 = τ .hs0) (h1 : σ .hs1 = τ .hs1)
    (h2 : σ .hbz = τ .hbz) (h3 : σ .e01 = τ .e01) (h5 : σ .e10 = τ .e10) (he : σ e = τ e)
    (h4 : ∀ q < C2 D, σ .ct2 (ccb D + t * C2 D + q) = τ .ct2 (ccb D + t * C2 D + q)) :
    ∀ q < CD D, sgF D (VAV D Sw v t σ) (σ e) q = sgF D (VAV D Sw v t τ) (τ e) q := by
  intro q hq
  have : q / (2 * D.K) < G4 D :=
    (Nat.div_lt_iff_lt_mul (by omega)).2 (by simp only [CD, G4] at hq ⊢; nlinarith)
  simp only [sgF]
  rw [VAV_congr hK h0 h1 h2 h3 h5 h4 _ this, he]

end Transfer

/-- **The facts after `n` passes** of the attribute loop, from `σ` to `σ'`. -/
structure PCt (D : Dims) (κ Sw : ℕ) (xb : ℕ → ℕ) (n : ℕ) (σ σ' : SB → ℕ → Rg D) : Prop where
  keep : ∀ b, wC b = false → σ' b = σ b
  mfr : ∀ r, (r < oa D ∨ oa D + n * C2 D ≤ r) → (r < oAin D κ ∨ oAin D κ + n * AD D ≤ r) →
    σ' .mpk2 r = σ .mpk2 r
  cfr : ∀ r, (r < ccb D ∨ ccb D + n * C2 D ≤ r) → (r < cci D κ ∨ cci D κ + n * CD D ≤ r) →
    σ' .ct2 r = σ .ct2 r
  ma : ∀ t < n, ∀ q < C2 D, σ' .mpk2 (oa D + t * C2 D + q) = aV D Sw (xb t) t σ q
  cb : ∀ t < n, ∀ q < C2 D, σ' .ct2 (ccb D + t * C2 D + q) = cV D Sw (xb t) t σ q
  mi0 : ∀ t < n, ∀ q < CD D, σ' .mpk2 (oAin D κ + t * AD D + q) =
    σ .hs0 (oIn D κ + t * CD D + q) + sgF D (VAV D Sw (xb t) t σ) (σ .e10) q
  mi1 : ∀ t < n, ∀ q < CD D, σ' .mpk2 (oAin D κ + t * AD D + CD D + q) =
    σ .hs1 (oIn D κ + t * CD D + q) + sgF D (VAV D Sw (xb t) t σ) (σ .e01) q
  ci : ∀ t < n, ∀ q < CD D, σ' .ct2 (cci D κ + t * CD D + q) =
    σ .hbz (oIn D κ + t * CD D + q) + σ .ct2 (cci D κ + t * CD D + q)

theorem pct_zero (D : Dims) (κ Sw : ℕ) (xb : ℕ → ℕ) (σ : SB → ℕ → Rg D) :
    PCt D κ Sw xb 0 σ σ :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem pct_step {D : Dims} {κ Sw : ℕ} {xb : ℕ → ℕ} {t : ℕ} {σ σt σ' : SB → ℕ → Rg D}
    (hK : 0 < D.K) (ht : t < κ) (hP : PCt D κ Sw xb t σ σt)
    (hC : CF D κ Sw (xb t) t σt σ') : PCt D κ Sw xb (t + 1) σ σ' := by
  have ht1 := mul_add_le_mul (n := C2 D) ht
  have ht2 := mul_add_le_mul (n := CD D) ht
  have ht3 := mul_add_le_mul (n := AD D) ht
  have k0 := hP.keep .hs0 rfl
  have k1 := hP.keep .hs1 rfl
  have kz := hP.keep .hbz rfl
  have e0 := hP.keep .e10 rfl
  have e1 := hP.keep .e01 rfl
  have hw : ∀ q < C2 D, σt .ct2 (ccb D + t * C2 D + q) = σ .ct2 (ccb D + t * C2 D + q) :=
    fun q hq => hP.cfr _ (Or.inr (by lor)) (Or.inl (by lor))
  refine ⟨fun b hb => by rw [hC.keep b hb, hP.keep b hb], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r h1 h2
    rw [hC.mfr r (by lor) (by lor), hP.mfr r (by lor) (by lor)]
  · intro r h1 h2
    rw [hC.cfr r (by lor) (by lor), hP.cfr r (by lor) (by lor)]
  · intro t' ht' q hq
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with ht' | rfl
    · have := mul_add_lt_mul (n := C2 D) ht' hq
      rw [hC.mfr _ (Or.inl (by lor)) (Or.inl (by lor)), hP.ma t' ht' q hq]
    · rw [hC.ma q hq, aV_congr k0 e0]
  · intro t' ht' q hq
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with ht' | rfl
    · have := mul_add_lt_mul (n := C2 D) ht' hq
      rw [hC.cfr _ (Or.inl (by lor)) (Or.inl (by lor)), hP.cb t' ht' q hq]
    · rw [hC.cb q hq, cV_congr k1 kz e1 hw q hq]
  · intro t' ht' q hq
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with ht' | rfl
    · have := mul_add_lt_mul (n := AD D) ht' (show q < AD D by lor)
      rw [hC.mfr _ (Or.inr (by lor)) (Or.inl (by lor)), hP.mi0 t' ht' q hq]
    · rw [hC.mi0 q hq, k0, sgVAV_congr hK .e10 k0 k1 kz e1 e0 e0 hw q hq]
  · intro t' ht' q hq
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with ht' | rfl
    · have := mul_add_lt_mul (n := AD D) ht' (show CD D + q < AD D by lor)
      rw [hC.mfr _ (Or.inr (by lor)) (Or.inl (by lor)), hP.mi1 t' ht' q hq]
    · rw [hC.mi1 q hq, k1, sgVAV_congr hK .e01 k0 k1 kz e1 e0 e1 hw q hq]
  · intro t' ht' q hq
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with ht' | rfl
    · have := mul_add_lt_mul (n := CD D) ht' hq
      rw [hC.cfr _ (Or.inr (by lor)) (Or.inl (by lor)), hP.ci t' ht' q hq]
    · rw [hC.ci q hq, kz, hP.cfr _ (Or.inr (by lor)) (Or.inr (by lor))]

variable {C : Consts}

/-- The body of the attribute loop. -/
def bodyCn (C : Consts) : List Node := [
  .call ⟨MonoMul, MonoMul.tm⟩ [oc C "N", oc C "K", .const 8, oc C "S"]
    [{ buf := "r.xb2", idx := { base := .const 0, terms := [("t", .const 1)] } }] [rf .r1],
  .call ⟨ScaleG, ScaleG.tm⟩ [.const 1, oc C "N", oc C "K"] [rf .r1, rf .e10] [rf .g2],
  .call ⟨RAdd, RAdd.tm⟩ [oc C "C2", oc C "N", oc C "K"]
    [rt .hs0 (.const 0) "t" (.mul (oc C "C2") (oc C "N")), rf .g2]
    [rt .mpk2 (.mul (oc C "oa") (oc C "N")) "t" (.mul (oc C "C2") (oc C "N"))],
  .call ⟨ScaleG, ScaleG.tm⟩ [.const 1, oc C "N", oc C "K"] [rf .r1, rf .e01] [rf .g3],
  .call ⟨RSub, RSub.tm⟩ [oc C "C2", oc C "N", oc C "K"]
    [rt .hs1 (.const 0) "t" (.mul (oc C "C2") (oc C "N")),
      rt .hbz (.const 0) "t" (.mul (oc C "C2") (oc C "N"))] [rf .cb],
  .call ⟨RAdd, RAdd.tm⟩ [oc C "C2", oc C "N", oc C "K"]
    [rf .cb, rt .ct2 (.mul (oc C "ccb") (oc C "N")) "t" (.mul (oc C "C2") (oc C "N"))] [rf .cb],
  .call ⟨RAdd, RAdd.tm⟩ [oc C "C2", oc C "N", oc C "K"] [rf .cb, rf .g3]
    [rt .ct2 (.mul (oc C "ccb") (oc C "N")) "t" (.mul (oc C "C2") (oc C "N"))],
  .copy (ri .Cm (.const 0)) (rt .mpk2 (.mul (oc C "oa") (oc C "N")) "t" (.mul (oc C "C2") (oc C "N")))
    (.mul (oc C "C2") (oc C "N")),
  .copy (ri .Cm (.mul (oc C "C2") (oc C "N")))
    (rt .ct2 (.mul (oc C "ccb") (oc C "N")) "t" (.mul (oc C "C2") (oc C "N")))
    (.mul (oc C "C2") (oc C "N")),
  .call ⟨GInvT, GInvT.tm⟩ [oc C "C2", oc C "N", oc C "K"] [rf .Cm] [rf .VA],
  .call ⟨ScaleG, ScaleG.tm⟩ [oc C "G4", oc C "N", oc C "K"] [rf .VA, rf .e10] [rf .big2],
  .call ⟨RAdd, RAdd.tm⟩ [oc C "CD", oc C "N", oc C "K"]
    [rt .hs0 (.mul (oc C "oIn") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N")), rf .big2]
    [rt .mpk2 (.mul (oc C "oAin") (oc C "N")) "t" (.mul (oc C "AD") (oc C "N"))],
  .call ⟨ScaleG, ScaleG.tm⟩ [oc C "G4", oc C "N", oc C "K"] [rf .VA, rf .e01] [rf .big2],
  .call ⟨RAdd, RAdd.tm⟩ [oc C "CD", oc C "N", oc C "K"]
    [rt .hs1 (.mul (oc C "oIn") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N")), rf .big2]
    [rt .mpk2 (.mul (.add (oc C "oAin") (oc C "CD")) (oc C "N")) "t" (.mul (oc C "AD") (oc C "N"))],
  .call ⟨RAdd, RAdd.tm⟩ [oc C "CD", oc C "N", oc C "K"]
    [rt .hbz (.mul (oc C "oIn") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N")),
      rt .ct2 (.mul (oc C "cci") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N"))]
    [rt .ct2 (.mul (oc C "cci") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N"))]]

variable (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)

/-- **One pass** `t` of the attribute loop. -/
theorem bodyC_run (env : String → ℕ) {t xv : ℕ} (ht : t < C.κ) {F : String → List ℕ}
    {σ : SB → ℕ → Rg C.D} (hrep : SRep C F σ) (hx : ((F "r.xb2").drop t).take 1 = [xv])
    (hxv : xv < 256) :
    ∃ F', Node.run (rcircuit C A kA a) kA HB (.seq (bodyCn C)) (bindVar env "t" t)
        (Eg C F ++ s.prefixed ap) = pure (Eg C F' ++ s.prefixed ap) ∧
      ∃ σ', SRep C F' σ' ∧ CF C.D C.κ C.S xv t σ σ' ∧
        ∀ x, (∀ b : SB, b.name ≠ x) → F' x = F x := by
  have hK := C.D.K_pos
  have ht1 := mul_add_le_mul (n := C2 C.D) ht
  have ht2 := mul_add_le_mul (n := CD C.D) ht
  have ht3 := mul_add_le_mul (n := AD C.D) ht
  have hi : (({ base := .const 0, terms := [("t", .const 1)] } : Index)).eval kA
      (bindVar env "t" t) = t := by
    simp only [Index.eval, Size.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bindVar, if_true]; ring
  have pN : ([oc C "N", oc C "K", .const 8, oc C "S"] : List Size).map
      (·.eval kA (bindVar env "t" t)) = [C.D.N, C.D.K, 8, C.S] := by
    simp only [List.map_cons, List.map_nil, Size.eval, oe_N, oe_K, oe_S']
  have p1 : ([.const 1, oc C "N", oc C "K"] : List Size).map (·.eval kA (bindVar env "t" t)) =
      [1, C.D.N, C.D.K] := by pse
  have pc : ([oc C "C2", oc C "N", oc C "K"] : List Size).map (·.eval kA (bindVar env "t" t)) =
      [C2 C.D, C.D.N, C.D.K] := by pse
  have pg : ([oc C "G4", oc C "N", oc C "K"] : List Size).map (·.eval kA (bindVar env "t" t)) =
      [G4 C.D, C.D.N, C.D.K] := by pse
  have pd : ([oc C "CD", oc C "N", oc C "K"] : List Size).map (·.eval kA (bindVar env "t" t)) =
      [CD C.D, C.D.N, C.D.K] := by pse
  have K0 : ∀ b, wC b = false → σ b = σ b := fun _ _ => rfl
  refine sx_seq (sx_outg (so_MonoMul (bo := .r1) (oo := 0) (Sw := C.S) (v := xv) hrep pN
    (by rw [hi]; exact hx) hxv (by ixe) (by bnd)) fun F1 σ1 hσ1 r1 u1 => ?_)
  have K1 := kst hσ1 rfl K0
  refine sx_outg (so_ScaleG (b0 := .r1) (b1 := .e10) (bo := .g2) (o0 := 0) (o1 := 0) (oo := 0)
    (mm := 1) (monoF C.D C.S xv) (σ .e10) r1 p1 (by ixe) (by bnd) (by ixe) (by bnd) (by ixe)
    (by bnd) (fun r hr => by rw [Nat.zero_add, hσ1, Function.update_self, upd_all _ _ _ hr])
    (fun r _ => by rw [Nat.zero_add, K1 .e10 rfl])) fun F2 σ2 hσ2 r2 u2 => ?_
  have K2 := kst hσ2 rfl K1
  refine sx_outg (so_RAdd (b0 := .hs0) (b1 := .g2) (bo := .mpk2) (o0 := t * C2 C.D) (o1 := 0)
    (oo := oa C.D + t * C2 C.D) (fun q => σ .hs0 (t * C2 C.D + q))
    (sgF C.D (monoF C.D C.S xv) (σ .e10)) r2 pc (by ixe) (by bnd) (by ixe) (by bnd) (by ixe)
    (by bnd) (fun r _ => by rw [K2 .hs0 rfl])
    (fun r hr => by rw [Nat.zero_add, hσ2, Function.update_self, upd_all _ _ _ (by lom)]; rfl))
    fun F3 σ3 hσ3 r3 u3 => ?_
  have K3 := kst hσ3 rfl K2
  refine sx_outg (so_ScaleG (b0 := .r1) (b1 := .e01) (bo := .g3) (o0 := 0) (o1 := 0) (oo := 0)
    (mm := 1) (monoF C.D C.S xv) (σ .e01) r3 p1 (by ixe) (by bnd) (by ixe) (by bnd) (by ixe)
    (by bnd) (fun r hr => by
      rw [Nat.zero_add, hσ3, Function.update_of_ne (by decide), hσ2,
        Function.update_of_ne (by decide), hσ1, Function.update_self, upd_all _ _ _ hr])
    (fun r _ => by rw [Nat.zero_add, K3 .e01 rfl])) fun F4 σ4 hσ4 r4 u4 => ?_
  have K4 := kst hσ4 rfl K3
  refine sx_outg (so_RSub (b0 := .hs1) (b1 := .hbz) (bo := .cb) (o0 := t * C2 C.D)
    (o1 := t * C2 C.D) (oo := 0) (fun q => σ .hs1 (t * C2 C.D + q))
    (fun q => σ .hbz (t * C2 C.D + q)) r4 pc (by ixe) (by bnd) (by ixe) (by bnd) (by ixe)
    (by bnd) (fun r _ => by rw [K4 .hs1 rfl]) (fun r _ => by rw [K4 .hbz rfl]))
    fun F5 σ5 hσ5 r5 u5 => ?_
  have K5 := kst hσ5 rfl K4
  have c4 : σ4 .ct2 = σ .ct2 := by
    rw [hσ4, Function.update_of_ne (by decide), hσ3, Function.update_of_ne (by decide), hσ2,
      Function.update_of_ne (by decide), hσ1, Function.update_of_ne (by decide)]
  refine sx_outg (so_RAdd (b0 := .cb) (b1 := .ct2) (bo := .cb) (o0 := 0)
    (o1 := ccb C.D + t * C2 C.D) (oo := 0)
    (fun q => σ .hs1 (t * C2 C.D + q) - σ .hbz (t * C2 C.D + q))
    (fun q => σ .ct2 (ccb C.D + t * C2 C.D + q)) r5 pc (by ixe) (by bnd) (by ixe) (by bnd)
    (by ixe) (by bnd) (fun r hr => by rw [Nat.zero_add, hσ5, Function.update_self, upd_all _ _ _ hr])
    (fun r _ => by rw [hσ5, Function.update_of_ne (by decide), c4])) fun F6 σ6 hσ6 r6 u6 => ?_
  have K6 := kst hσ6 rfl K5
  refine sx_outg (so_RAdd (b0 := .cb) (b1 := .g3) (bo := .ct2) (o0 := 0) (o1 := 0)
    (oo := ccb C.D + t * C2 C.D)
    (fun q => σ .hs1 (t * C2 C.D + q) - σ .hbz (t * C2 C.D + q) +
      σ .ct2 (ccb C.D + t * C2 C.D + q))
    (sgF C.D (monoF C.D C.S xv) (σ .e01)) r6 pc (by ixe) (by bnd) (by ixe) (by bnd) (by ixe)
    (by bnd) (fun r hr => by rw [Nat.zero_add, hσ6, Function.update_self, upd_all _ _ _ hr])
    (fun r hr => by
      rw [Nat.zero_add, hσ6, Function.update_of_ne (by decide), hσ5,
        Function.update_of_ne (by decide), hσ4, Function.update_self, upd_all _ _ _ (by lom)]; rfl))
    fun F7 σ7 hσ7 r7 u7 => ?_
  have K7 := kst hσ7 rfl K6
  have m3 : σ6 .mpk2 = σ3 .mpk2 := by
    rw [hσ6, Function.update_of_ne (by decide), hσ5, Function.update_of_ne (by decide), hσ4,
      Function.update_of_ne (by decide)]
  have m7 : σ7 .mpk2 = σ3 .mpk2 := by rw [hσ7, Function.update_of_ne (by decide), m3]
  refine sx_outg (so_copy (b0 := .mpk2) (bo := .Cm) (o0 := oa C.D + t * C2 C.D) (oo := 0)
    (n := C2 C.D) r7 (by sze) (by ixe) (by bnd) (by ixe) (by bnd)) fun F8 σ8 hσ8 r8 u8 => ?_
  have K8 := kst hσ8 rfl K7
  refine sx_outg (so_copy (b0 := .ct2) (bo := .Cm) (o0 := ccb C.D + t * C2 C.D) (oo := C2 C.D)
    (n := C2 C.D) r8 (by sze) (by ixe) (by bnd) (by ixe) (by bnd)) fun F9 σ9 hσ9 r9 u9 => ?_
  have K9 := kst hσ9 rfl K8
  have hcm : ∀ r < 2 * C2 C.D, σ9 .Cm (0 + r) = CmV C.D C.S xv t σ r := by
    intro r hr
    rw [Nat.zero_add, hσ9, Function.update_self]
    by_cases h : r < C2 C.D
    · rw [upd_out _ _ (Or.inl h), hσ8, Function.update_self, upd_all _ _ _ h, m7, hσ3,
        Function.update_self, upd_in _ _ h, CmV, if_pos h]; rfl
    · rw [upd_at (by omega) (by omega), hσ8, Function.update_of_ne (by decide), hσ7,
        Function.update_self, upd_in _ _ (by omega), CmV, if_neg h]; rfl
  refine sx_outg (so_GInvT (b0 := .Cm) (bo := .VA) (o0 := 0) (oo := 0) (n := C2 C.D)
    (CmV C.D C.S xv t σ) r9 pc (by ixe) (by bnd) (by ixe) (by lor) hcm)
    fun F10 σ10 hσ10 r10 u10 => ?_
  have K10 := kst hσ10 rfl K9
  have hva : ∀ r < G4 C.D, σ10 .VA (0 + r) = VAV C.D C.S xv t σ r := fun r hr => by
    rw [Nat.zero_add, hσ10, Function.update_self, upd_all _ _ _ (by lor)]; rfl
  refine sx_outg (so_ScaleG (b0 := .VA) (b1 := .e10) (bo := .big2) (o0 := 0) (o1 := 0) (oo := 0)
    (mm := G4 C.D) (VAV C.D C.S xv t σ) (σ .e10) r10 pg (by ixe) (by bnd) (by ixe) (by bnd)
    (by ixe) (by lor) hva (fun r _ => by rw [Nat.zero_add, K10 .e10 rfl]))
    fun F11 σ11 hσ11 r11 u11 => ?_
  have K11 := kst hσ11 rfl K10
  have m11 : σ11 .mpk2 = σ3 .mpk2 := by
    rw [hσ11, Function.update_of_ne (by decide), hσ10, Function.update_of_ne (by decide), hσ9,
      Function.update_of_ne (by decide), hσ8, Function.update_of_ne (by decide), m7]
  refine sx_outg (so_RAdd (b0 := .hs0) (b1 := .big2) (bo := .mpk2) (o0 := oIn C.D C.κ + t * CD C.D)
    (o1 := 0) (oo := oAin C.D C.κ + t * AD C.D) (fun q => σ .hs0 (oIn C.D C.κ + t * CD C.D + q))
    (sgF C.D (VAV C.D C.S xv t σ) (σ .e10)) r11 pd (by ixe) (by bnd) (by ixe) (by bnd) (by ixe)
    (by lor) (fun r _ => by rw [K11 .hs0 rfl])
    (fun r hr => by rw [Nat.zero_add, hσ11, Function.update_self, upd_all _ _ _ (by lor)]; rfl))
    fun F12 σ12 hσ12 r12 u12 => ?_
  have K12 := kst hσ12 rfl K11
  refine sx_outg (so_ScaleG (b0 := .VA) (b1 := .e01) (bo := .big2) (o0 := 0) (o1 := 0) (oo := 0)
    (mm := G4 C.D) (VAV C.D C.S xv t σ) (σ .e01) r12 pg (by ixe) (by bnd) (by ixe) (by bnd)
    (by ixe) (by lor)
    (fun r hr => by
      rw [hσ12, Function.update_of_ne (by decide), hσ11, Function.update_of_ne (by decide)]
      exact hva r hr)
    (fun r _ => by rw [Nat.zero_add, K12 .e01 rfl])) fun F13 σ13 hσ13 r13 u13 => ?_
  have K13 := kst hσ13 rfl K12
  refine sx_outg (so_RAdd (b0 := .hs1) (b1 := .big2) (bo := .mpk2) (o0 := oIn C.D C.κ + t * CD C.D)
    (o1 := 0) (oo := oAin C.D C.κ + t * AD C.D + CD C.D)
    (fun q => σ .hs1 (oIn C.D C.κ + t * CD C.D + q))
    (sgF C.D (VAV C.D C.S xv t σ) (σ .e01)) r13 pd (by ixe) (by bnd) (by ixe) (by bnd) (by ixe)
    (by lor) (fun r _ => by rw [K13 .hs1 rfl])
    (fun r hr => by rw [Nat.zero_add, hσ13, Function.update_self, upd_all _ _ _ (by lor)]; rfl))
    fun F14 σ14 hσ14 r14 u14 => ?_
  have K14 := kst hσ14 rfl K13
  have c14 : σ14 .ct2 = σ7 .ct2 := by
    rw [hσ14, Function.update_of_ne (by decide), hσ13, Function.update_of_ne (by decide), hσ12,
      Function.update_of_ne (by decide), hσ11, Function.update_of_ne (by decide), hσ10,
      Function.update_of_ne (by decide), hσ9, Function.update_of_ne (by decide), hσ8,
      Function.update_of_ne (by decide)]
  have c7 : ∀ r, (r < ccb C.D + t * C2 C.D ∨ ccb C.D + t * C2 C.D + C2 C.D ≤ r) →
      σ7 .ct2 r = σ .ct2 r := fun r hr => by
    rw [hσ7, Function.update_self, upd_out _ _ hr, hσ6, Function.update_of_ne (by decide), hσ5,
      Function.update_of_ne (by decide), c4]
  refine sx_outg (so_RAdd (b0 := .hbz) (b1 := .ct2) (bo := .ct2) (o0 := oIn C.D C.κ + t * CD C.D)
    (o1 := cci C.D C.κ + t * CD C.D) (oo := cci C.D C.κ + t * CD C.D)
    (fun q => σ .hbz (oIn C.D C.κ + t * CD C.D + q))
    (fun q => σ .ct2 (cci C.D C.κ + t * CD C.D + q)) r14 pd (by ixe) (by bnd) (by ixe) (by bnd)
    (by ixe) (by bnd) (fun r _ => by rw [K14 .hbz rfl])
    (fun r hr => by rw [c14, c7 _ (Or.inr (by lom))]))
    fun F15 σ15 hσ15 r15 u15 => sx_nil ⟨σ15, r15, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact kst hσ15 rfl K14
  · intro r h1 h2
    rw [hσ15, Function.update_of_ne (by decide), hσ14, Function.update_self,
      upd_out _ _ (by lor), hσ13, Function.update_of_ne (by decide), hσ12, Function.update_self,
      upd_out _ _ (by lor), m11, hσ3, Function.update_self, upd_out _ _ h1, hσ2,
      Function.update_of_ne (by decide), hσ1, Function.update_of_ne (by decide)]
  · intro r h1 h2
    rw [hσ15, Function.update_self, upd_out _ _ h2, c14, c7 r h1]
  · intro q hq
    rw [hσ15, Function.update_of_ne (by decide), hσ14, Function.update_self,
      upd_out _ _ (by lom), hσ13, Function.update_of_ne (by decide), hσ12, Function.update_self,
      upd_out _ _ (by lom), m11, hσ3, Function.update_self, upd_in _ _ hq]; rfl
  · intro q hq
    rw [hσ15, Function.update_self, upd_out _ _ (by lom), c14, hσ7, Function.update_self,
      upd_in _ _ hq]; rfl
  · intro q hq
    rw [hσ15, Function.update_of_ne (by decide), hσ14, Function.update_self,
      upd_out _ _ (by lom), hσ13, Function.update_of_ne (by decide), hσ12, Function.update_self,
      upd_in _ _ hq]
  · intro q hq
    rw [hσ15, Function.update_of_ne (by decide), hσ14, Function.update_self, upd_in _ _ hq]
  · intro q hq
    rw [hσ15, Function.update_self, upd_in _ _ hq]
  · intro x hx
    rw [u15 x hx, u14 x hx, u13 x hx, u12 x hx, u11 x hx, u10 x hx, u9 x hx, u8 x hx, u7 x hx,
      u6 x hx, u5 x hx, u4 x hx, u3 x hx, u2 x hx, u1 x hx]

theorem take_drop_one {l : List ℕ} {t : ℕ} (h : t < l.length) :
    (l.drop t).take 1 = [l.getD t 0] := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem _ _ h]; rfl

theorem xb2_ne : ∀ b : SB, b.name ≠ "r.xb2" := by intro b; cases b <;> decide

/-- **Phase C**: the attribute loop, with the facts `PCt … κ`. -/
theorem phaseC (env : String → ℕ) {F : String → List ℕ} {σ : SB → ℕ → Rg C.D}
    (hrep : SRep C F σ) {xbl : List ℕ} (hxb : F "r.xb2" = xbl) (hlen : xbl.length = C.κ)
    (h256 : ∀ v ∈ xbl, v < 256) {ns : List Node} {Q : (String → List ℕ) → Prop}
    (k : ∀ F' σ', SRep C F' σ' → PCt C.D C.κ C.S (fun t => xbl.getD t 0) C.κ σ σ' →
      (∀ x, (∀ b : SB, b.name ≠ x) → F' x = F x) → SEx C A kA a s ns env F' Q) :
    SEx C A kA a s (.loop "t" (oc C "kk") (.seq (bodyCn C)) :: ns) env F Q := by
  let I : ℕ → (String → List ℕ) → Prop := fun n F' => ∃ σ', SRep C F' σ' ∧
    PCt C.D C.κ C.S (fun t => xbl.getD t 0) n σ σ' ∧ (∀ x, (∀ b : SB, b.name ≠ x) → F' x = F x)
  refine sx_node (I := I C.κ) ?_ fun F' ⟨σ', r', hP, u'⟩ => k F' σ' r' hP u'
  have := sx_loop (C := C) (A := A) (kA := kA) (a := a) (s := s) (i := "t") (sz := oc C "kk")
    (body := .seq (bodyCn C)) (env := env) (I := I) (F := F)
    ⟨σ, hrep, pct_zero _ _ _ _ _, fun _ _ => rfl⟩ ?_
  · simpa only [Size.eval, oe_kk] using this
  intro t ht F1 ⟨σ1, r1, hP, u1⟩
  simp only [Size.eval, oe_kk] at ht
  have hl : t < xbl.length := by omega
  obtain ⟨F2, hrun, σ2, r2, hC, u2⟩ := bodyC_run A kA a s env ht r1
    (xv := xbl.getD t 0) (by rw [u1 _ xb2_ne, hxb]; exact take_drop_one hl)
    (by rw [List.getD_eq_getElem _ _ hl]; exact h256 _ (List.getElem_mem hl))
  exact ⟨F2, hrun, σ2, r2, pct_step C.D.K_pos ht hP hC, fun x hx => by rw [u2 x hx, u1 x hx]⟩

end AdvancedCryptography.ExpLUT.Red.Oracle

end
