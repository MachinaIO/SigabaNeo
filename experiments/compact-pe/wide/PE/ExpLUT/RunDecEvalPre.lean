import PE.ExpLUT.RunTensor
import PE.ExpLUT.RunDecEvalBase
import PE.ExpLUT.RunDecShort

/-!
# The first part of an evaluation step

`eval_pre`: for an abstract size environment with the values of `dims`, `evalPre` at step `i`
writes `Ar = mulPK A (A^in_i)`, `cr = mulCT A (C^in_i) (c^in_i) c` and the table coefficients
read from `tab` and `mode`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Matrix Dim
open AdvancedCryptography.PE.BranchingProgram

/-- The sizes of an evaluation step: the values of the named sizes at the dimensions `D`. -/
structure eval_EnvOK (D : Dims) (κ : ℕ) (env : String → ℕ) : Prop where
  N : env "N" = D.N
  K : env "K" = D.K
  C2 : env "C2" = nC2 D
  M4 : env "M4" = nM4 D
  G4 : env "G4" = nC2 D * nC2 D
  AD : env "AD" = nAD D
  CD : env "CD" = nCD D
  oAin : env "oAin" = oAin D κ
  oa : env "oa" = oa D
  ccb : env "ccb" = ccb D
  cci : env "cci" = cci D κ
  W : env "W" = 2 ^ D.b
  b : env "b" = D.b

theorem eval_EnvOK_bindVar {D : Dims} {κ : ℕ} {env : String → ℕ} (he : eval_EnvOK D κ env)
    (x : String) (k : ℕ)
    (hx : x ∉ ["N", "K", "C2", "M4", "G4", "AD", "CD", "oAin", "oa", "ccb", "cci", "W", "b"]) :
    eval_EnvOK D κ (bindVar env x k) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [bindVar]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h1)), he.N]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h2)), he.K]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h3)), he.C2]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h4)), he.M4]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h5)), he.G4]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h6)), he.AD]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h7)), he.CD]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h8)), he.oAin]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h9)), he.oa]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h10)), he.ccb]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h11)), he.cci]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h12)), he.W]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h13)), he.b]

/-! ### Bounds in the words -/

section Bounds

variable {D : Dims} {κ : ℕ}

theorem eval_nMPK_eq : nMPK D κ = oAin D κ + κ * nAD D + (D.b * nAD D + 2) := by
  simp only [nMPK, oAin, oA0, oa, oH, nBC, nJ2, nM4, nC2, nAD]; ring

theorem eval_nMPK_eq' : nMPK D κ = oa D + κ * nC2 D + (nM4 D + κ * nAD D + D.b * nAD D + 2) := by
  simp only [nMPK, oa, oH, nBC, nJ2, nM4, nC2, nAD]; ring

theorem eval_nCT_eq : nCT D κ = ccb D + κ * nC2 D + (κ * nCD D + nC2 D + 1) := by
  simp only [nCT, ccb, cca, ch, nBC, nJ2, nC2, nCD]; ring

theorem eval_nCT_eq' : nCT D κ = cci D κ + κ * nCD D + (nC2 D + 1) := by
  simp only [nCT, cci, ccb, cca, ch, nBC, nJ2, nC2, nCD]; ring

theorem eval_lt_Ain {i r : ℕ} (hi : i < κ) (hr : r < nAD D) :
    oAin D κ + i * nAD D + r < nMPK D κ := by
  have := mul_add_lt_mul hi hr
  rw [eval_nMPK_eq]; omega

theorem eval_lt_a {i r : ℕ} (hi : i < κ) (hr : r < nC2 D) :
    oa D + i * nC2 D + r < nMPK D κ := by
  have := mul_add_lt_mul hi hr
  rw [eval_nMPK_eq']; omega

theorem eval_lt_cinBot {i r : ℕ} (hi : i < κ) (hr : r < nC2 D) :
    ccb D + i * nC2 D + r < nCT D κ := by
  have := mul_add_lt_mul hi hr
  rw [eval_nCT_eq]; omega

theorem eval_lt_cin {i r : ℕ} (hi : i < κ) (hr : r < nCD D) :
    cci D κ + i * nCD D + r < nCT D κ := by
  have := mul_add_lt_mul hi hr
  rw [eval_nCT_eq']; omega

end Bounds

theorem eval_sum_col {D : Dims} {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ u ∈ Finset.range (nC2 D), g u = ∑ c : Col D.K, g (colIdx c) :=
  (sum_col_eq_range (D := D) _ g fun _ => rfl).symm

theorem eval_fin2 (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-! ### `evalPre` -/

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))

set_option maxHeartbeats 1000000 in
include hc in
/-- **`evalPre` at step `i`.** -/
theorem eval_pre {D : Dims} {env : String → ℕ} (he : eval_EnvOK D κ env) {i : ℕ}
    (hienv : env "i" = i) (hi : i < κ) {s : Store} (hsafe : SafeAll impl κ evalPre env)
    (hs : Fits impl κ env s) {mpk : MPKt D κ} {k : Keyt D} {ct : CTt D κ}
    (hw : WordsAt D κ mpk k ct s) {A : Matrix (Fin 2) (Col D.K) (Rg D)} {cv : Col D.K → Rg D}
    (hA : MatAt D s "Acur" 0 A) (hcv : ColAt D s "ccur" 0 cv) :
    Good NF (fun s' => Fits impl κ env s' ∧
        (∀ b, b ∉ writesAll evalPre → s'.lookup b = s.lookup b) ∧
        MatAt D s' "Ar" 0 (mulPK (setting D) A (mpk.Ain ⟨i, hi⟩)) ∧
        ColAt D s' "cr" 0 (mulCT (setting D) A (cinMat (mpk.a ⟨i, hi⟩) (ct.cinBot ⟨i, hi⟩))
          (ct.cin ⟨i, hi⟩) cv) ∧
        ∀ j < 2 ^ D.b, rv D.N D.K s' "coef" j =
          if ((s.lookup "mode").getD #[]).toList.getD i 0 = 0 then
            lutc D.N D.K D.b (fun u => monoX D.N ^ ((s.lookup "tab").getD #[]).toList.getD
              (i * 2 ^ D.b + u) 0) j
          else lutc D.N D.K D.b (fun u => ((((s.lookup "tab").getD #[]).toList.getD
              (i * 2 ^ D.b + u) 0 : ℕ) : RR D.N D.K)) j)
      (Node.runAll impl κ H evalPre env s) := by
  obtain ⟨hN, hK, hC2, hM4, hG4, hAD, hCD, hoAin, hoa, hccb, hcci, hW, hb⟩ := he
  have hK0 := D.K_pos
  simp only [evalPre, SafeAll] at hsafe
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := hsafe
  simp only [evalPre, Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  have i0 : Index.eval κ env { base := 0, terms := [] } = 0 * D.N := by
    simp [Index.eval]
  -- `VA = G⁻¹(Acur)`
  refine good_bind NF (eval_gInvT impl κ H NF hc h1 hs
    (by simp only [List.map_cons, List.map_nil, Size.eval, hC2, hN, hK]) i0 i0 hA)
    fun s1 ⟨hs1, hk1, hVA1, _⟩ => ?_
  -- `Ar = A^in_i · VA`
  refine good_bind NF (ringResultShort impl κ H NF hc h2 hs1
    hN hK (mm := nM4 D) (n := nC2 D * nC2 D) (ox := oAin D κ + i * nAD D)
    hM4 hG4 (by constructor <;> decide)
    (by intro r c ci cj; simp [ShortRow.wordAt, Index.eval, Size.eval, bindVar, hoAin, hienv, hAD,
      hG4, hN]; ring)
    (eval_ginvAt_short hVA1))
    fun s2 ⟨hs2, hk2, hv2⟩ => ?_
  -- `Cm = [a_i; cinBot_i]`
  refine good_bind NF (copy_ring impl κ H NF hc h3 hs2 (N := D.N) (K := D.K) (n := nC2 D)
    (os := oa D + i * nC2 D) (od := 0)
    (by simp only [Size.eval, hC2, hN])
    (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hoa,
      hienv, hC2, hN]) i0)
    fun s3 ⟨hs3, hk3, hv3, _⟩ => ?_
  refine good_bind NF (copy_ring impl κ H NF hc h4 hs3 (N := D.N) (K := D.K) (n := nC2 D)
    (os := ccb D + i * nC2 D) (od := nC2 D)
    (by simp only [Size.eval, hC2, hN])
    (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hccb,
      hienv, hC2, hN])
    (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hC2, hN]))
    fun s4 ⟨hs4, hk4, hv4, hp4⟩ => ?_
  -- `x2 = c^in_i · VA`
  have hVA4 : eval_GinvAt s4 "VA" 0 A := fun ri x => by
    rw [rv_congr (hk4 "VA" (by decide)), rv_congr (hk3 "VA" (by decide)),
      rv_congr (hk2 "VA" (by decide))]
    exact hVA1 ri x
  refine good_bind NF (ringResultShort impl κ H NF hc h5 hs4
    hN hK (mm := nC2 D) (n := nC2 D * nC2 D) (ox := cci D κ + i * nCD D)
    hC2 hG4 (by constructor <;> decide)
    (by intro r c ci cj; simp [ShortRow.wordAt, Index.eval, Size.eval, bindVar, hcci, hienv, hCD,
      hG4, hN]; ring)
    (eval_ginvAt_short hVA4))
    fun s5 ⟨hs5, hk5, hv5⟩ => ?_
  -- the matrix `Cm`
  have hCm : MatAt D s4 "Cm" 0 (cinMat (mpk.a ⟨i, hi⟩) (ct.cinBot ⟨i, hi⟩)) := by
    intro a c
    rcases eval_fin2 a with rfl | rfl
    · have hc' := colIdx_lt c
      rw [show (0 : ℕ) + (((0 : Fin 2) : ℕ) * nC2 D + colIdx c) = colIdx c by simp,
        hp4 _ (Or.inl (by omega)), show colIdx c = 0 + colIdx c by simp, hv3 _ hc',
        rv_congr (hk2 "mpk" (by decide)), rv_congr (hk1 "mpk" (by decide)),
        hw.1 _ (by have := eval_lt_a hi hc'; omega)]
      have := getD_mpkList_a mpk ⟨i, hi⟩ c
      rw [show ((⟨i, hi⟩ : Fin κ) : ℕ) = i from rfl] at this
      exact this
    · have hc' := colIdx_lt c
      rw [show (0 : ℕ) + (((1 : Fin 2) : ℕ) * nC2 D + colIdx c) = nC2 D + colIdx c by simp,
        hv4 _ hc', rv_congr (hk3 "ct" (by decide)), rv_congr (hk2 "ct" (by decide)),
        rv_congr (hk1 "ct" (by decide)), hw.2.2 _ (by have := eval_lt_cinBot hi hc'; omega)]
      have := getD_ctList_cinBot ct ⟨i, hi⟩ c
      rw [show ((⟨i, hi⟩ : Fin κ) : ℕ) = i from rfl] at this
      exact this
  -- `VC = G⁻¹(Cm)`
  refine good_bind NF (eval_gInvT impl κ H NF hc (D := D) (A := cinMat (mpk.a ⟨i, hi⟩) (ct.cinBot ⟨i, hi⟩)) h6 hs5
    (by simp only [List.map_cons, List.map_nil, Size.eval, hC2, hN, hK]) i0 i0
    (fun a c => by rw [rv_congr (hk5 "Cm" (by decide))]; exact hCm a c))
    fun s6 ⟨hs6, hk6, hVC6, _⟩ => ?_
  -- `x3 = VC · ccur`
  refine good_bind NF (Tensor.ctResult impl κ H NF hc h7 hs6 hN hK hK0 hC2
    (oy := 0) (by decide) (by decide) (by decide)
    (by intro r c; simp [Index.eval, Size.eval, bindVar, hN, Nat.mul_comm]))
    fun s7 ⟨hs7, hk7, hv7⟩ => ?_
  -- `cr = x2 + x3`
  refine good_bind NF (radd_ring impl κ H NF hc hK0 h8 hs7 (n := nC2 D) (ox := 0) (oy := 0) (oz := 0)
    (by simp only [List.map_cons, List.map_nil, Size.eval, hC2, hN, hK]) i0 i0 i0)
    fun s8 ⟨hs8, hk8, hv8, _⟩ => ?_
  -- the coefficients
  refine good_mono NF ?_ (eval_lutCoefs impl κ H NF hc (N := D.N) (b := D.b) (ox := i * 2 ^ D.b)
    (oy := i) (oz := 0) hK0 h9 hs8
    (by simp only [List.map_cons, List.map_nil, Size.eval, hb, hN, hK])
    (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hienv, hW])
    (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hienv]) i0)
  rintro s9 ⟨hs9, hk9, hv9, -⟩
  -- the values
  have hVA1' : ∀ ri x, rv D.N D.K s1 "VA" (colIdx ri * nC2 D + colIdx x) =
      (setting D).ginv A x ri := by
    intro ri x
    have h := hVA1 ri x
    rwa [Nat.zero_add] at h
  have hVA : ∀ ri x, rv D.N D.K s4 "VA" (colIdx ri * nC2 D + colIdx x) = (setting D).ginv A x ri := by
    intro ri x
    rw [rv_congr (hk4 "VA" (by decide)), rv_congr (hk3 "VA" (by decide)),
      rv_congr (hk2 "VA" (by decide))]
    exact hVA1' ri x
  have hAr : MatAt D s2 "Ar" 0 (mulPK (setting D) A (mpk.Ain ⟨i, hi⟩)) := by
    intro a j
    rw [hv2 _ (by have := eval_mat_lt a j; omega)]
    simp only [Nat.div_one, Nat.mod_one, Nat.zero_mul, Nat.zero_add]
    rw [eval_sum_col2]
    simp only [mulPK, Matrix.of_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun ri _ => Finset.sum_congr rfl fun x _ => ?_
    have hm1 : rv D.N D.K s1 "mpk" (oAin D κ + i * nAD D + ((↑a * nC2 D + colIdx j) *
        (nC2 D * nC2 D) + (colIdx ri * nC2 D + colIdx x))) = mpk.Ain ⟨i, hi⟩ (ri.1, j, ri.2) a x := by
      have := getD_mpkList_Ain mpk ⟨i, hi⟩ a j ri x
      rw [show ((⟨i, hi⟩ : Fin κ) : ℕ) = i from rfl] at this
      rw [show oAin D κ + i * nAD D + ((↑a * nC2 D + colIdx j) * (nC2 D * nC2 D) +
          (colIdx ri * nC2 D + colIdx x)) = oAin D κ + i * nAD D + adIdx a j ri x by
        simp only [adIdx]; ring, rv_congr (hk1 "mpk" (by decide)),
        hw.1 _ (eval_lt_Ain hi (adIdx_lt a j ri x))]
      exact this
    exact congrArg₂ (· * ·) hm1 (hVA1' ri x)
  have hx2 : ∀ j : Col D.K, rv D.N D.K s5 "x2" (colIdx j) =
      ∑ ri : Col D.K, (ct.cin ⟨i, hi⟩ (ri.1, j, ri.2) ᵥ* (setting D).ginv A) ri := by
    intro j
    rw [show colIdx j = 0 + colIdx j by simp, hv5 _ (by have := colIdx_lt j; omega)]
    simp only [Nat.div_one, Nat.mod_one, Nat.zero_mul, Nat.zero_add]
    rw [eval_sum_col2]
    simp only [Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun ri _ => Finset.sum_congr rfl fun x _ => ?_
    have hc1 : rv D.N D.K s4 "ct" (cci D κ + i * nCD D + (colIdx j * (nC2 D * nC2 D) +
        (colIdx ri * nC2 D + colIdx x))) = ct.cin ⟨i, hi⟩ (ri.1, j, ri.2) x := by
      have := getD_ctList_cin ct ⟨i, hi⟩ j ri x
      rw [show ((⟨i, hi⟩ : Fin κ) : ℕ) = i from rfl] at this
      rw [show cci D κ + i * nCD D + (colIdx j * (nC2 D * nC2 D) + (colIdx ri * nC2 D + colIdx x)) =
          cci D κ + i * nCD D + cdIdx j ri x by simp only [cdIdx]; ring,
        rv_congr (hk4 "ct" (by decide)), rv_congr (hk3 "ct" (by decide)),
        rv_congr (hk2 "ct" (by decide)), rv_congr (hk1 "ct" (by decide)),
        hw.2.2 _ (eval_lt_cin hi (cdIdx_lt j ri x))]
      exact this
    exact congrArg₂ (· * ·) hc1 (hVA ri x)
  have hx3 : ∀ j : Col D.K, rv D.N D.K s7 "x3" (colIdx j) =
      ∑ ri : Col D.K, digits (setting D) (cinMat (mpk.a ⟨i, hi⟩) (ct.cinBot ⟨i, hi⟩))
        (ri.1, j, ri.2) * cv ri := by
    intro j
    rw [show colIdx j = 0 + colIdx j by simp, hv7 _ (by have := colIdx_lt j; omega)]
    simp only [Nat.div_one, Nat.mod_one, Nat.zero_mul, Nat.zero_add]
    rw [eval_sum_col]
    refine Finset.sum_congr rfl fun ri _ => ?_
    have hv := hVC6 j ri
    rw [Nat.zero_add] at hv
    rw [hv, rv_congr (hk6 "ccur" (by decide)), rv_congr (hk5 "ccur" (by decide)),
      rv_congr (hk4 "ccur" (by decide)), rv_congr (hk3 "ccur" (by decide)),
      rv_congr (hk2 "ccur" (by decide)), rv_congr (hk1 "ccur" (by decide)),
      show colIdx ri = 0 + colIdx ri by simp, hcv ri, digits_eq]
    exact congrArg (· * cv ri) (ginv_eq_binaryDigit D _ ri.1 ri.2 j)
  have hcr : ColAt D s8 "cr" 0 (mulCT (setting D) A (cinMat (mpk.a ⟨i, hi⟩) (ct.cinBot ⟨i, hi⟩))
      (ct.cin ⟨i, hi⟩) cv) := by
    intro j
    rw [hv8 _ (colIdx_lt j)]
    beta_reduce
    have e2 := (rv_congr (hk7 "x2" (by decide)) (0 + colIdx j)).trans
      ((rv_congr (hk6 "x2" (by decide)) (0 + colIdx j)).trans ((Nat.zero_add (colIdx j)).symm ▸ hx2 j))
    have e3 : rv D.N D.K s7 "x3" (0 + colIdx j) = _ := (Nat.zero_add (colIdx j)).symm ▸ hx3 j
    refine (congrArg₂ (· + ·) e2 e3).trans ?_
    exact Finset.sum_add_distrib.symm
  refine ⟨hs9, fun b hb' => ?_, fun a j => ?_, fun j => ?_, fun j hj => ?_⟩
  · simp only [evalPre, shortRows, ShortRow.row, ShortRow.clear, ShortRow.grid, ShortRow.cell,
      ShortRow.fold, ShortRow.loRef_buf, ShortRow.slotRef_buf, ShortRow.bucketRef_buf,
      ShortRow.outRef_buf, ctRows, dotRow, writesAll, writes, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hb'
    obtain ⟨b1, ba, _, _, b2, b3, b4, _, _, _, b5, b6, b7, _, _, b8, b9⟩ := hb'
    rw [hk9 _ b9, hk8 _ b8, hk7 _ (by simp [b7, ba]), hk6 _ b6, hk5 _ (by simp [b5, ba]), hk4 _ b4, hk3 _ b3, hk2 _ (by simp [b2, ba]), hk1 _ b1]
  · rw [rv_congr (hk9 "Ar" (by decide)), rv_congr (hk8 "Ar" (by decide)),
      rv_congr (hk7 "Ar" (by decide)), rv_congr (hk6 "Ar" (by decide)),
      rv_congr (hk5 "Ar" (by decide)), rv_congr (hk4 "Ar" (by decide)),
      rv_congr (hk3 "Ar" (by decide))]
    exact hAr a j
  · rw [rv_congr (hk9 "cr" (by decide))]
    exact hcr j
  · rw [show j = 0 + j by simp, hv9 _ hj]
    have ht : s8.lookup "tab" = s.lookup "tab" := by
      rw [hk8 _ (by decide), hk7 _ (by decide), hk6 _ (by decide), hk5 _ (by decide),
        hk4 _ (by decide), hk3 _ (by decide), hk2 _ (by decide), hk1 _ (by decide)]
    have hm : s8.lookup "mode" = s.lookup "mode" := by
      rw [hk8 _ (by decide), hk7 _ (by decide), hk6 _ (by decide), hk5 _ (by decide),
        hk4 _ (by decide), hk3 _ (by decide), hk2 _ (by decide), hk1 _ (by decide)]
    simp only [Nat.zero_add]
    rw [ht, hm]

end Run

end AdvancedCryptography.ExpLUT.Arch
