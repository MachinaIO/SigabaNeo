import PE.ExpLUT.ReductionKeySimBeta
import PE.ExpLUT.ReductionKeySimDigit
import PE.ExpLUT.ReductionKeySimLiterals

/-!
# Fresh input step in simulated evaluation

The first two copy nodes assemble the two rows of the input ciphertext. The product with
its gadget inverse is the first term accumulated by the circuit. The digit and scaled fresh
programming blocks provide the two remaining terms of `simMul`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Sim

open SigabaNeo.Encode

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle


set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

variable {D : Dims} {κ : ℕ} {C : Consts} {F₀ : String → List ℕ} {env : String → ℕ}
  {σ σ₀ : Mem C.D} {m : MPKt C.D C.κ} {ct : CTt C.D C.κ} {zr : Bits C.D C.κ}
  {Fb : BP (Pos C.κ)} {x : Pos C.κ → ℕ} {i : Pos C.κ} {A : Mat C.D} {R : RMat C.D}

theorem cin_at {m : MPKt D κ} {ct : CTt D κ} {f g u : ℕ → Rg D}
    (hm : ListAt D f (mpkList m)) (hc : ListAt D g (ctList ct)) (i : Pos κ) :
    MatAtK D (upd (upd u 0 (C2 D) (fun q ↦ f (Arch.oa D + i * C2 D + q)))
      (C2 D) (C2 D) (fun q ↦ g (Arch.ccb D + i * C2 D + q))) 0
        (cinMat (S := setting D) (m.a i) (ct.cinBot i)) := by
  intro a c
  fin_cases a
  · simp only [zero_mul, zero_add, upd_lt (c_lt c), upd_all _ _ _ (c_lt c)]
    exact read_a hm i c
  · simp only [one_mul, zero_add, upd_in _ _ (c_lt c)]
    exact read_bot hc i c

def inputProd (C : Consts) : List Node :=
  [.copy (refK .Cm) (refK .mpk (atBase C "oa" "i" "C2")) (.mul (z C "C2") (z C "N")),
   .copy (refK .Cm (addr C (z C "C2"))) (refK .ct (atBase C "ccb" "i" "C2"))
     (.mul (z C "C2") (z C "N")),
   gi C .Cm .VC, matProd C (z C "nL") (refK .R) (refK .VC) (refK .Rr)]

theorem rr_start (C : Consts) : 0 + nR C.D ≤ KB.Rr.len C.D C.κ := by
  rw [zero_add]
  exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

set_option maxHeartbeats 800000 in
theorem seqInputProd (hi : env "i" = i) (hm : ListAt C.D (σ .mpk) (mpkList m))
    (hc : ListAt C.D (σ .ct) (ctList ct)) (hR : SimAt C.D (σ .R) 0 R) :
    Seq C F₀ env (inputProd C) σ (fun τ ↦ Frame σ τ [.Cm, .VC, .Rr] ∧
      SimAt C.D (τ .Rr) 0 (R * (setting C.D).ginv
        (cinMat (S := setting C.D) (m.a i) (ct.cinBot i)))) := by
  have ha : Arch.oa C.D + i * C2 C.D + C2 C.D ≤ EncRun.P C.D C.κ := by
    have := mul_add_le_mul (n := C2 C.D) i.isLt
    unfold EncRun.P Arch.od Arch.oAaut Arch.oAin Arch.oA0
    omega
  have hb : Arch.ccb C.D + i * C2 C.D + C2 C.D ≤ Cc C.D C.κ := by
    have := mul_add_le_mul (n := C2 C.D) i.isLt
    unfold Cc Arch.ccm Arch.cc0 Arch.cci
    omega
  have h2 : C2 C.D + C2 C.D = M4 C.D := (two_mul _).symm.trans (twoC2 _)
  unfold inputProd
  refine Seq.step (stepCopy (x := .mpk) (dst := .Cm) (n := C2 C.D)
    (ox := Arch.oa C.D + i * C2 C.D) (oo := 0) (by intro; simIx)
    (by intro; simp only [Index.eval, atBase, addr, z, Size.eval, oe_oa, oe_C2, oe_N, hi,
      List.map_nil, List.sum_nil, add_zero]) ha (by intro; simIx)
    (show 0 + C2 C.D ≤ M4 C.D by omega)) ?_
  refine Seq.step (stepCopy (x := .ct) (dst := .Cm) (n := C2 C.D)
    (ox := Arch.ccb C.D + i * C2 C.D) (oo := C2 C.D) (by intro; simIx)
    (by intro; simp only [Index.eval, atBase, addr, z, Size.eval, oe_ccb, oe_C2, oe_N, hi,
      List.map_nil, List.sum_nil, add_zero]) hb (by intro; simIx) h2.le) ?_
  refine Seq.step (stepGI (x := .Cm) (dst := .VC) le_rfl le_rfl) ?_
  refine Seq.step (stepMatProd (x := .R) (y := .VC) (dst := .Rr) (m := nL C.D)
    (ox := 0) (oo := 0) (by intro; simIx) (by intro; simIx)
    (by rw [zero_add]; exact le_rfl) le_rfl (by intro; simIx) (rr_start C)) (Seq.nil ?_)
  refine ⟨(((Frame.refl.put (by decide)).put (by decide)).put (by decide)).put (by decide), ?_⟩
  rw [write_eq, write_ne (by decide : KB.R ≠ .VC), write_ne (by decide : KB.R ≠ .Cm),
    write_ne (by decide : KB.R ≠ .Cm), write_eq, write_eq, write_eq, write_ne (by decide : KB.ct ≠ .Cm)]
  exact simProd_at hR (gAt_write (cin_at hm hc i))

set_option maxHeartbeats 800000 in
theorem seqStart (hi : env "i" = i) (hm : ListAt C.D (σ .mpk) (mpkList m))
    (hc : ListAt C.D (σ .ct) (ctList ct)) (hA : MatAtK C.D (σ .Acur) 0 A)
    (hR : SimAt C.D (σ .R) 0 R) :
    Seq C F₀ env (mulStart C) σ (fun τ ↦ Frame σ τ [.VA, .Ar, .Cm, .VC, .Rr] ∧
      GAt C.D (τ .VA) A ∧ MatAtK C.D (τ .Ar) 0 (mulPK (setting C.D) A (m.Ain i)) ∧
      SimAt C.D (τ .Rr) 0 (R * (setting C.D).ginv
        (cinMat (S := setting C.D) (m.a i) (ct.cinBot i)))) := by
  have ha : Arch.oAin C.D C.κ + i * AD C.D + AD C.D ≤ EncRun.P C.D C.κ := by
    have := mul_add_le_mul (n := AD C.D) i.isLt
    unfold EncRun.P Arch.od Arch.oAaut
    omega
  change Seq _ _ _ (gi C .Acur .VA :: mulDigit C "oAin" "i" .Ar :: inputProd C) _ _
  refine Seq.step (stepGI (x := .Acur) (dst := .VA) le_rfl le_rfl) ?_
  have hg : GAt C.D (write σ .VA 0 (G4 C.D) (ginvF C.D (σ .Acur)) .VA) A := by
    rw [write_eq]
    exact gAt_write hA
  refine Seq.cons (runDigit (src := "oAin") (v := "i") (dst := .Ar)
    (Ad := m.Ain i) (by intro; simp only [Index.eval, atBase, addr, z, Size.eval, oe_oAin, oe_AD,
      oe_N, hi, List.map_nil, List.sum_nil, add_zero]) ha
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos C.D.b)) ?_ hg) ?_
  · rw [write_ne (by decide)]
    exact read_Ain hm i
  rintro τ ⟨hf, ha'⟩
  have hτ : Frame σ τ [.VA, .Ar] := (Frame.refl.put (by decide)).trans (hf.weaken (by decide))
  refine Run.mono (seqInputProd (m := m) (ct := ct) (R := R) hi ?_ ?_ ?_) ?_
  · rw [hτ .mpk (by decide)]; exact hm
  · rw [hτ .ct (by decide)]; exact hc
  · rw [hτ .R (by decide)]; exact hR
  rintro ρ ⟨hρ, hr⟩
  refine ⟨(hτ.weaken (by decide)).trans (hρ.weaken (by decide)), ?_, ?_, hr⟩
  · rw [hρ .VA (by decide), hf .VA (by decide)]
    exact hg
  · rw [hρ .Ar (by decide)]
    exact ha'

theorem smul_beta (μ : Rg D) (k : RowId D) (Z : BMat D) :
    jβ (S := setting D) (J := Jh D) k (μ • Z) = μ • jβ k Z := by
  apply Matrix.ext
  intro l c
  rw [Matrix.smul_apply]
  rcases l with ⟨u, w⟩ | ⟨u, h, d⟩
  · rw [jβ_left, jβ_left]
    split
    · exact Matrix.smul_apply ..
    · rw [smul_zero]
  · rw [jβ_right, jβ_right, smul_zero]

theorem input_formula (A M : Mat D) (R : RMat D) (μ : Rg D) (Z : BMat D) (Zd : ZMat D) :
    R * (setting D).ginv M + jβ (setting D).row0 (columnSum A Zd) +
        jβ (setting D).row0 (μ • Z) =
      simMul A M μ R (jβ (setting D).row0 Z) (fun d ↦ jβ (setting D).row0 (Zd d)) := by
  rw [smul_beta, simMul, simS_beta, add_comm (_ * _)]

set_option maxHeartbeats 1400000 in
/-- The input product followed by the two programming updates, the address and the lookup
coefficients. The two monomial arguments are read from the head's words. -/
theorem seqMul (hi : env "i" = i) (h : HeadOut C F₀ σ₀ m ct x zr Fb)
    (hσ : Frame σ₀ σ simW) (hA : MatAtK C.D (σ .Acur) 0 A) (hR : SimAt C.D (σ .R) 0 R) :
    Seq C F₀ env (mulSeg C) σ (fun τ ↦ Frame σ τ simW ∧
      MatAtK C.D (τ .Ar) 0 (mulPK (setting C.D) A (m.Ain i)) ∧
      SimAt C.D (τ .Rr) 0 (simMul A ((evalData (helperMap C.D) m ct).Cin i)
        ((setting C.D).E.X ^ Fb.state x i) R
        ((simFreshOf (helperMap C.D) (program zr)).Zin i)
        ((simFreshOf (helperMap C.D) (program zr)).Rin i)) ∧
      τ .mu2 0 = (setting C.D).E.X ^ (Fb.state x i + Fb.w * x (Fb.read i)) ∧
      (∀ j < 2 ^ C.D.b, τ .coef j = Fb.coefs (setting C.D) i j)) := by
  have hm : ListAt C.D (σ .mpk) (mpkList m) := by rw [hσ .mpk (by decide)]; exact h.mpk
  have hc : ListAt C.D (σ .ct) (ctList ct) := by rw [hσ .ct (by decide)]; exact h.ct
  have hZ : ZmAt C.D C.κ (σ .Zm) zr := by rw [hσ .Zm (by decide)]; exact h.zm
  have ho : oIn C.D C.κ + i * CD C.D + CD C.D ≤ nP C.D C.κ := by
    have := mul_add_le_mul (n := CD C.D) i.isLt
    unfold nP oAu
    omega
  unfold mulSeg
  refine Seq.append (seqStart hi hm hc hA hR) ?_
  rintro τ ⟨hτ, hg, ha, hr⟩
  refine Seq.cons (runAddDigits (src := "oIn") (v := "i") (q := .const 0)
    (i := (setting C.D).row0) (Z := (program zr).Rin i) (by decide) (by rw [oe_oIn, hi]) ho
    (rr_start C) (by intros; simp [Size.eval, Setting.row0]) ?_ hg) ?_
  · rw [hτ .Zm (by decide)]
    exact read_Rin hZ i
  intro ρ hρ
  refine Seq.step (stepState h.fits hi i.isLt h.zst) ?_
  refine Seq.cons (runAddZ (Z := (program zr).Z i) hi i.isLt ?_
    (monoRead ρ .mu (Fb.state x i))) ?_
  · rw [monoWrite, write_ne (by decide), hρ.1 .Zm (by decide), hτ .Zm (by decide)]
    exact read_Z hZ i
  intro ξ hξ
  refine Seq.step (stepAddress h.fits hi i.isLt h.ust) ?_
  refine Seq.step (stepCoef h.fits hi i.isLt h.T h.tab h.mode) (Seq.nil ?_)
  have hframe : Frame σ ρ simW := (hτ.weaken (by decide)).trans (hρ.1.weaken (by decide))
  have hframe' : Frame σ ξ simW :=
    (hframe.put (by decide : KB.mu ∈ simW)).trans (hξ.1.weaken (by decide))
  refine ⟨(hframe'.put (by decide : KB.mu2 ∈ simW)).put (by decide), ?_, ?_, ?_, ?_⟩
  · rw [write_ne (by decide), monoWrite, write_ne (by decide), hξ.1 .Ar (by decide),
      monoWrite, write_ne (by decide), hρ.1 .Ar (by decide)]
    exact ha
  · rw [write_ne (by decide), monoWrite, write_ne (by decide)]
    have h₁ := hρ.matrix hr
    have h₂ := hξ.matrix (by rw [monoWrite, write_ne (by decide)]; exact h₁)
    rw [input_formula] at h₂
    exact h₂
  · rw [write_ne (by decide)]
    exact monoRead ..
  · intro j hj
    rw [write_eq, upd_all _ _ _ hj]

end AdvancedCryptography.ExpLUT.Red.Key.Sim

end
