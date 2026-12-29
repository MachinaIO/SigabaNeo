import PE.ExpLUT.RunDecEvalBase
import PE.ExpLUT.RunPKRows
import PE.ExpLUT.RunDecState

/-!
# The nodes of the rounds at the matrix level

Predicates on stores for the decompositions `G⁻¹(M)` (`rounds_GinvAt`, stored column-major) and
the digit tensors (`rounds_AdAt`, `rounds_CdAt`), index arithmetic, and one lemma per kind of
node of `roundsLoop`: `Aut` of a matrix or row, `GInvT` of a matrix, the `MatMulT` products
(`mulPK`, the first sum of `mulCT`, `H G⁻¹(M)`, `v G⁻¹(M)`), `RSub` on the bottom row and `RAdd`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Matrix Dim

/-! ### Predicates -/

section Preds

variable (D : Dims)

/-- `G⁻¹(M)` at element `0` of buffer `b`, column-major: entry `(ri, c)` at `colIdx c (2K) + colIdx ri`. -/
def rounds_GinvAt (s : Store) (b : String) (M : Matrix (Fin 2) (Col D.K) (Rg D)) : Prop :=
  ∀ c ri : Col D.K, rv D.N D.K s b (colIdx c * nC2 D + colIdx ri) = (setting D).ginv M ri c

/-- A digit tensor of matrices at element `o` of buffer `b` (the order of `adL`). -/
def rounds_AdAt (s : Store) (b : String) (o : ℕ) (Ad : Dig D.K → Matrix (Fin 2) (Col D.K) (Rg D)) :
    Prop :=
  ∀ (a : Fin 2) (j ri c : Col D.K), rv D.N D.K s b (o + adIdx a j ri c) = Ad (ri.1, j, ri.2) a c

/-- A digit tensor of rows at element `o` of buffer `b` (the order of `cdL`). -/
def rounds_CdAt (s : Store) (b : String) (o : ℕ) (cd : Dig D.K → Col D.K → Rg D) : Prop :=
  ∀ j ri c : Col D.K, rv D.N D.K s b (o + cdIdx j ri c) = cd (ri.1, j, ri.2) c

variable {D}

theorem rounds_matAt_congr {s s' : Store} {b : String} {o : ℕ} {M : Matrix (Fin 2) (Col D.K) (Rg D)}
    (h : s'.lookup b = s.lookup b) (hM : MatAt D s b o M) : MatAt D s' b o M :=
  fun a c => (rv_congr h _).trans (hM a c)

theorem rounds_colAt_congr {s s' : Store} {b : String} {o : ℕ} {v : Col D.K → Rg D}
    (h : s'.lookup b = s.lookup b) (hv : ColAt D s b o v) : ColAt D s' b o v :=
  fun c => (rv_congr h _).trans (hv c)

theorem rounds_ginvAt_congr {s s' : Store} {b : String} {M : Matrix (Fin 2) (Col D.K) (Rg D)}
    (h : s'.lookup b = s.lookup b) (hM : rounds_GinvAt D s b M) : rounds_GinvAt D s' b M :=
  fun c ri => (rv_congr h _).trans (hM c ri)

theorem rounds_adAt_congr {s s' : Store} {b : String} {o : ℕ} {Ad : Dig D.K → Matrix (Fin 2) (Col D.K) (Rg D)}
    (h : s'.lookup b = s.lookup b) (hA : rounds_AdAt D s b o Ad) : rounds_AdAt D s' b o Ad :=
  fun a j ri c => (rv_congr h _).trans (hA a j ri c)

theorem rounds_cdAt_congr {s s' : Store} {b : String} {o : ℕ} {cd : Dig D.K → Col D.K → Rg D}
    (h : s'.lookup b = s.lookup b) (hA : rounds_CdAt D s b o cd) : rounds_CdAt D s' b o cd :=
  fun j ri c => (rv_congr h _).trans (hA j ri c)

end Preds

/-! ### Index arithmetic -/

section Arith

variable {D : Dims}

theorem rounds_entry_lt (a : Fin 2) (c : Col D.K) : (a : ℕ) * nC2 D + colIdx c < nM4 D := by
  have := mul_add_lt_mul a.isLt (colIdx_lt c); simp only [nM4, nC2] at this ⊢; omega

theorem rounds_q_div (c ri : Col D.K) : (colIdx c * nC2 D + colIdx ri) / (2 * D.K) = colIdx c := by
  have h1 := colIdx_lt ri
  have hK := D.K_pos
  rw [show colIdx c * nC2 D + colIdx ri = colIdx ri + (2 * D.K) * colIdx c by unfold nC2; ring,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (show colIdx ri < 2 * D.K from h1), zero_add]

theorem rounds_q_mod (c ri : Col D.K) : (colIdx c * nC2 D + colIdx ri) % (2 * D.K) = colIdx ri := by
  have h1 := colIdx_lt ri
  rw [show colIdx c * nC2 D + colIdx ri = colIdx ri + (2 * D.K) * colIdx c by unfold nC2; ring,
    Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt h1

theorem rounds_ri_div (ri : Col D.K) : colIdx ri / D.K = ri.1 := by
  have hK := D.K_pos
  rw [show colIdx ri = ri.2 + D.K * ri.1 by unfold colIdx; ring, Nat.add_mul_div_left _ _ hK,
    Nat.div_eq_of_lt ri.2.isLt, zero_add]

theorem rounds_q_modK (c ri : Col D.K) : (colIdx c * nC2 D + colIdx ri) % D.K = ri.2 := by
  rw [show colIdx c * nC2 D + colIdx ri = ri.2 + D.K * (ri.1 + 2 * colIdx c) by
    unfold colIdx nC2; ring, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt ri.2.isLt

theorem rounds_row_div (a : Fin 2) (c : Col D.K) : ((a : ℕ) * nC2 D + colIdx c) / nC2 D = a := by
  have h1 := colIdx_lt c
  rw [show (a : ℕ) * nC2 D + colIdx c = colIdx c + nC2 D * a by ring,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h1, zero_add]

theorem rounds_row_mod (a : Fin 2) (c : Col D.K) : ((a : ℕ) * nC2 D + colIdx c) % nC2 D = colIdx c := by
  rw [show (a : ℕ) * nC2 D + colIdx c = colIdx c + nC2 D * a by ring, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (colIdx_lt c)

theorem rounds_sum_range_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∀ m : ℕ, ∑ c ∈ Finset.range (m * n), f c = ∑ u ∈ Finset.range m, ∑ v ∈ Finset.range n, f (u * n + v)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, ← rounds_sum_range_mul n f m, show (m + 1) * n = m * n + n by ring,
      Finset.sum_range_add]

theorem rounds_sum_cols2 {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ c ∈ Finset.range (nC2 D * nC2 D), g c =
      ∑ ri : Col D.K, ∑ x : Col D.K, g (colIdx ri * nC2 D + colIdx x) := by
  rw [rounds_sum_range_mul]
  symm
  refine sum_col_eq_range _ (fun u => ∑ v ∈ Finset.range (nC2 D), g (u * nC2 D + v)) fun ri => ?_
  exact (sum_col_eq_range _ _ fun x => rfl).symm

theorem rounds_sum_cols {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ c ∈ Finset.range (nC2 D), g c = ∑ x : Col D.K, g (colIdx x) :=
  (sum_col_eq_range _ _ fun _ => rfl).symm

end Arith

/-! ### The nodes -/

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))
variable {D : Dims} {env : String → ℕ} {s : Store}

include hc in
/-- `GInvT` of a matrix. -/
theorem rounds_ginv {ps : List Size} {x z : Ref} {ox : ℕ}
    (hsafe : Safe impl κ (.call ⟨GInvT, GInvT.tm⟩ ps [x] [z]) env) (hs : Fits impl κ env s)
    (hps : ps.map (·.eval κ env) = [nC2 D, D.N, D.K]) (hx : x.idx.eval κ env = ox * D.N)
    (hz : z.idx.eval κ env = 0) {M : Matrix (Fin 2) (Col D.K) (Rg D)} (hM : MatAt D s x.buf ox M) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ z.buf → s'.lookup c = s.lookup c) ∧
      rounds_GinvAt D s' z.buf M) (Node.run impl κ H (.call ⟨GInvT, GInvT.tm⟩ ps [x] [z]) env s) := by
  refine good_mono NF ?_ (gInvT_ring impl κ H NF hc D.K_pos hsafe hs hps hx
    (hz.trans (zero_mul _).symm))
  rintro s' ⟨hf, hkeep, hval, -⟩
  refine ⟨hf, hkeep, fun c ri => ?_⟩
  have h := hval (colIdx c * nC2 D + colIdx ri) (mul_add_lt_mul (colIdx_lt c) (colIdx_lt ri))
  rw [zero_add] at h
  rw [h]
  try dsimp only
  rw [rounds_q_mod, rounds_q_div, rounds_q_modK, rounds_ri_div, hM]
  exact (ginv_eq_binaryDigit D M ri.1 ri.2 c).symm

include hc in
/-- The rounds use the same zero-offset matrix view as the evaluation loop. -/
theorem rounds_digitRows {x z : String}
    (hsafe : Safe impl κ (digitRows x z) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K) (hC2 : env "C2" = nC2 D)
    (sep : x ≠ z) {M : Matrix (Fin 2) (Col D.K) (Rg D)} (hM : MatAt D s x 0 M) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ z → s'.lookup c = s.lookup c) ∧
      rounds_GinvAt D s' z M) (Node.run impl κ H (digitRows x z) env s) := by
  refine good_mono NF ?_ (eval_digitRows impl κ H NF hc hsafe hs hN hK hC2 sep hM)
  rintro s' ⟨hf, hk, hv, -⟩
  exact ⟨hf, hk, fun c ri => by simpa only [Nat.zero_add] using hv c ri⟩

include hc in
/-- `Aut` by `g^{2^t}` of a matrix. -/
theorem rounds_autMat {ps : List Size} {x z : Ref} {ox t : ℕ}
    (hsafe : Safe impl κ (.call ⟨Aut, Aut.tm⟩ ps [x] [z]) env) (hs : Fits impl κ env s)
    (hps : ps.map (·.eval κ env) = [nM4 D, D.N, D.K, 2 ^ D.b, 2 ^ t, 0])
    (hx : x.idx.eval κ env = ox * D.N) (hz : z.idx.eval κ env = 0)
    {M : Matrix (Fin 2) (Col D.K) (Rg D)} (hM : MatAt D s x.buf ox M) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ z.buf → s'.lookup c = s.lookup c) ∧
      MatAt D s' z.buf 0 (autMat (setting D) ((setting D).kf t) M))
      (Node.run impl κ H (.call ⟨Aut, Aut.tm⟩ ps [x] [z]) env s) := by
  refine good_mono NF ?_ (aut_ring impl κ H NF hc D.K_pos hsafe hs hps hx
    (hz.trans (zero_mul _).symm))
  rintro s' ⟨hf, hkeep, hval, -⟩
  refine ⟨hf, hkeep, fun a c => ?_⟩
  rw [hval _ (rounds_entry_lt a c)]
  try dsimp only
  rw [hM]
  show _ = (setting D).E.σ ((setting D).kf t) (M a c)
  rw [sigma_kf]
  rfl

include hc in
/-- `Aut` by `g^{2^t}` of a row. -/
theorem rounds_autRow {ps : List Size} {x z : Ref} {ox t : ℕ}
    (hsafe : Safe impl κ (.call ⟨Aut, Aut.tm⟩ ps [x] [z]) env) (hs : Fits impl κ env s)
    (hps : ps.map (·.eval κ env) = [nC2 D, D.N, D.K, 2 ^ D.b, 2 ^ t, 0])
    (hx : x.idx.eval κ env = ox * D.N) (hz : z.idx.eval κ env = 0)
    {v : Col D.K → Rg D} (hv : ColAt D s x.buf ox v) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ z.buf → s'.lookup c = s.lookup c) ∧
      ColAt D s' z.buf 0 (autRow (setting D) ((setting D).kf t) v))
      (Node.run impl κ H (.call ⟨Aut, Aut.tm⟩ ps [x] [z]) env s) := by
  refine good_mono NF ?_ (aut_ring impl κ H NF hc D.K_pos hsafe hs hps hx
    (hz.trans (zero_mul _).symm))
  rintro s' ⟨hf, hkeep, hval, -⟩
  refine ⟨hf, hkeep, fun c => ?_⟩
  rw [hval _ (colIdx_lt c)]
  try dsimp only
  rw [hv]
  show _ = (setting D).E.σ ((setting D).kf t) (v c)
  rw [sigma_kf]
  rfl

include hc in
/-- `MatMulT` of a digit tensor by `G⁻¹(M)`: `mulPK`. -/
theorem rounds_mulPK {x : Ref} {z : String} {ox : ℕ}
    (hsafe : Safe impl κ (tensorRows "M4" x z) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hm : env "M4" = nM4 D) (hn : env "G4" = nC2 D * nC2 D)
    (sep : Tensor.Apart x z)
    (hx : ∀ r c, x.idx.eval κ (bindVar (bindVar env "row" r) "col" c) =
      (ox + (r*(nC2 D * nC2 D)+c))*D.N)
    {Ad : Dig D.K → Matrix (Fin 2) (Col D.K) (Rg D)} {M : Matrix (Fin 2) (Col D.K) (Rg D)}
    (hA : rounds_AdAt D s x.buf ox Ad) (hM : rounds_GinvAt D s "VA" M) :
    Good NF (fun s' => Fits impl κ env s' ∧ Tensor.Keep s s' z ∧
      MatAt D s' z 0 (mulPK (setting D) M Ad))
      (Node.run impl κ H (tensorRows "M4" x z) env s) := by
  refine good_mono NF ?_ (Tensor.ringResult impl κ H NF hc hsafe hs
    hN hK D.K_pos hm hn sep hx)
  rintro s' ⟨hf, hkeep, hval⟩
  refine ⟨hf, hkeep, fun a j => ?_⟩
  rw [hval _ (by rw [Nat.mul_one]; exact rounds_entry_lt a j)]
  try dsimp only
  simp only [Nat.div_one, Nat.mod_one, zero_mul, zero_add]
  rw [rounds_sum_cols2]
  simp only [mulPK, Matrix.of_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ri _ => Finset.sum_congr rfl fun x' _ => ?_
  try dsimp only
  rw [hM]
  congr 1
  refine (congrArg (rv D.N D.K s x.buf) ?_).trans (hA a j ri x')
  unfold adIdx
  ring

include hc in
/-- `MatMulT` of a digit tensor of rows by `G⁻¹(M)`: the first sum of `mulCT`. -/
theorem rounds_mulCd {x : Ref} {z : String} {ox : ℕ}
    (hsafe : Safe impl κ (tensorRows "C2" x z) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hm : env "C2" = nC2 D) (hn : env "G4" = nC2 D * nC2 D)
    (sep : Tensor.Apart x z)
    (hx : ∀ r c, x.idx.eval κ (bindVar (bindVar env "row" r) "col" c) =
      (ox + (r*(nC2 D * nC2 D)+c))*D.N)
    {cd : Dig D.K → Col D.K → Rg D} {M : Matrix (Fin 2) (Col D.K) (Rg D)}
    (hA : rounds_CdAt D s x.buf ox cd) (hM : rounds_GinvAt D s "VA" M) :
    Good NF (fun s' => Fits impl κ env s' ∧ Tensor.Keep s s' z ∧
      ColAt D s' z 0 (fun j => ∑ ri : Col D.K, (cd (ri.1, j, ri.2) ᵥ* (setting D).ginv M) ri))
      (Node.run impl κ H (tensorRows "C2" x z) env s) := by
  refine good_mono NF ?_ (Tensor.ringResult impl κ H NF hc hsafe hs
    hN hK D.K_pos hm hn sep hx)
  rintro s' ⟨hf, hkeep, hval⟩
  refine ⟨hf, hkeep, fun j => ?_⟩
  rw [hval _ (by rw [Nat.mul_one]; exact colIdx_lt j)]
  simp only [Nat.div_one, Nat.mod_one, zero_mul, zero_add]
  rw [rounds_sum_cols2]
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun ri _ => Finset.sum_congr rfl fun x' _ => ?_
  rw [hM]
  congr 1
  refine (congrArg (rv D.N D.K s x.buf) ?_).trans (hA j ri x')
  unfold cdIdx
  ring

include hc in
/-- `MatMulT` of a matrix by `G⁻¹(M)` (`p = 2K`): the product `Hm G⁻¹(M)`, written at `oz`. -/
theorem rounds_mulH {ps : List Size} {x y z : Ref} {ox oz : ℕ}
    (hsafe : Safe impl κ (.call ⟨MatMulT, MatMulT.tm⟩ ps [x, y] [z]) env) (hs : Fits impl κ env s)
    (hps : ps.map (·.eval κ env) = [2, nC2 D, nC2 D, D.N, D.K])
    (hx : x.idx.eval κ env = ox * D.N) (hy : y.idx.eval κ env = 0) (hz : z.idx.eval κ env = oz * D.N)
    {Hm : Matrix (Fin 2) (Col (setting D).τ) (Rg D)} {M : Matrix (Fin 2) (Col D.K) (Rg D)}
    (hH : MatAt D s x.buf ox Hm) (hM : rounds_GinvAt D s y.buf M) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ z.buf → s'.lookup c = s.lookup c) ∧
      MatAt D s' z.buf oz (Hm * (setting D).ginv M) ∧
      ∀ p, (p + 1 ≤ oz ∨ oz + nM4 D ≤ p) → rv D.N D.K s' z.buf p = rv D.N D.K s z.buf p)
      (Node.run impl κ H (.call ⟨MatMulT, MatMulT.tm⟩ ps [x, y] [z]) env s) := by
  refine good_mono NF ?_ (matMulT_ring impl κ H NF hc D.K_pos hsafe hs hps hx
    (hy.trans (zero_mul _).symm) hz)
  rintro s' ⟨hf, hkeep, hval, hfr⟩
  refine ⟨hf, hkeep, fun a j => ?_, fun p hp => hfr p ?_⟩
  · rw [hval _ (by have := rounds_entry_lt a j; simp only [nM4, nC2] at this ⊢; omega)]
    try dsimp only
    rw [rounds_row_div, rounds_row_mod, rounds_sum_cols]
    simp only [Matrix.mul_apply, zero_add]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [hM, hH]
  · rcases hp with hp | hp
    · exact Or.inl hp
    · right; simp only [nM4, nC2] at hp ⊢; omega

include hc in
/-- Scalar products of a matrix by `G⁻¹(M)`, written at `oz`. -/
theorem rounds_pkRows {x y z : String} {xb zb : Size} {ox oz : ℕ}
    (hsafe : Safe impl κ (pkRows x y z xb zb) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K) (hn : env "C2" = nC2 D)
    (sep : PKRows.Apart x y z) (bases : PKRows.Bases κ env xb zb D.N ox oz)
    {Hm : Matrix (Fin 2) (Col (setting D).τ) (Rg D)} {M : Matrix (Fin 2) (Col D.K) (Rg D)}
    (hH : MatAt D s x ox Hm) (hM : rounds_GinvAt D s y M) :
    Good NF (fun s' => Fits impl κ env s' ∧ Tensor.Keep s s' z ∧
      MatAt D s' z oz (Hm * (setting D).ginv M) ∧
      ∀ p, (p + 1 ≤ oz ∨ oz + nM4 D ≤ p) → rv D.N D.K s' z p = rv D.N D.K s z p)
      (Node.run impl κ H (pkRows x y z xb zb) env s) := by
  refine good_mono NF ?_ (PKRows.ringResult impl κ H NF hc hsafe hs hN hK D.K_pos hn
    (by unfold nC2; have := D.K_pos; omega) sep bases)
  rintro s' ⟨hf, hkeep, hval, hfr⟩
  refine ⟨hf, hkeep, fun a j => ?_, fun p hp => hfr p ?_⟩
  · rw [hval _ (by have := rounds_entry_lt a j; simp only [nM4, nC2] at this ⊢; omega)]
    rw [rounds_row_div, rounds_row_mod, rounds_sum_cols]
    simp only [Matrix.mul_apply, zero_add]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [hM, hH]
  · rcases hp with hp | hp
    · exact Or.inl hp
    · right; simp only [nM4, nC2] at hp ⊢; omega

include hc in
/-- `MatMulT` of `G⁻¹(M)` by a row: `v G⁻¹(M)`. -/
theorem rounds_vecG {ps : List Size} {x y z : Ref} {oy : ℕ}
    (hsafe : Safe impl κ (.call ⟨MatMulT, MatMulT.tm⟩ ps [x, y] [z]) env) (hs : Fits impl κ env s)
    (hps : ps.map (·.eval κ env) = [nC2 D, nC2 D, 1, D.N, D.K])
    (hx : x.idx.eval κ env = 0) (hy : y.idx.eval κ env = oy * D.N) (hz : z.idx.eval κ env = 0)
    {M : Matrix (Fin 2) (Col D.K) (Rg D)} {v : Col D.K → Rg D}
    (hM : rounds_GinvAt D s x.buf M) (hv : ColAt D s y.buf oy v) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ z.buf → s'.lookup c = s.lookup c) ∧
      ColAt D s' z.buf 0 (v ᵥ* (setting D).ginv M))
      (Node.run impl κ H (.call ⟨MatMulT, MatMulT.tm⟩ ps [x, y] [z]) env s) := by
  refine good_mono NF ?_ (matMulT_ring impl κ H NF hc D.K_pos hsafe hs hps
    (hx.trans (zero_mul _).symm) hy (hz.trans (zero_mul _).symm))
  rintro s' ⟨hf, hkeep, hval, -⟩
  refine ⟨hf, hkeep, fun j => ?_⟩
  rw [hval _ (by rw [Nat.mul_one]; exact colIdx_lt j)]
  try dsimp only
  simp only [Nat.div_one, Nat.mod_one, zero_mul, zero_add]
  rw [rounds_sum_cols]
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [hM, hv, mul_comm]

include hc in
/-- Row-wise dot products of the transposed inverse with a ciphertext vector. -/
theorem rounds_vecG_rows {x z : String} {y : Ref} {oy : ℕ}
    (hsafe : Safe impl κ (ctRows x y z) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K) (hn : env "C2" = nC2 D)
    (dest : z ≠ "Ak") (left : x ∉ [z, "Ak"]) (right : y.buf ∉ [z, "Ak"])
    (hy : ∀ r c, y.idx.eval κ (bindVar (bindVar env "row" r) "col" c) = (oy+c)*D.N)
    {M : Matrix (Fin 2) (Col D.K) (Rg D)} {v : Col D.K → Rg D}
    (hM : rounds_GinvAt D s x M) (hv : ColAt D s y.buf oy v) :
    Good NF (fun s' => Fits impl κ env s' ∧ Tensor.Keep s s' z ∧
      ColAt D s' z 0 (v ᵥ* (setting D).ginv M))
      (Node.run impl κ H (ctRows x y z) env s) := by
  refine good_mono NF ?_ (Tensor.ctResult impl κ H NF hc hsafe hs hN hK D.K_pos hn
    dest left right hy)
  rintro s' ⟨hf, hkeep, hval⟩
  refine ⟨hf, hkeep, fun j => ?_⟩
  rw [hval _ (by rw [Nat.mul_one]; exact colIdx_lt j)]
  simp only [Nat.div_one, Nat.mod_one, zero_mul, zero_add]
  rw [rounds_sum_cols]
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [hM, hv, mul_comm]

include hc in
/-- `RSub` on the bottom row of `σ(H)`: the gadget ciphertext `gcAut`. -/
theorem rounds_gcAut {ps : List Size} {x y z : Ref} {k : ℕ}
    (hsafe : Safe impl κ (.call ⟨RSub, RSub.tm⟩ ps [x, y] [z]) env) (hs : Fits impl κ env s)
    (hps : ps.map (·.eval κ env) = [nC2 D, D.N, D.K]) (hxz : x.buf = z.buf)
    (hx : x.idx.eval κ env = nC2 D * D.N) (hy : y.idx.eval κ env = 0)
    (hz : z.idx.eval κ env = nC2 D * D.N)
    {Hk : Matrix (Fin 2) (Col D.K) (Rg D)} {hk : Col D.K → Rg D}
    (hM : MatAt D s z.buf 0 (autMat (setting D) k Hk)) (hw : ColAt D s y.buf 0 (autRow (setting D) k hk)) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ z.buf → s'.lookup c = s.lookup c) ∧
      MatAt D s' z.buf 0 (gcAut (setting D) k Hk hk))
      (Node.run impl κ H (.call ⟨RSub, RSub.tm⟩ ps [x, y] [z]) env s) := by
  refine good_mono NF ?_ (rsub_ring impl κ H NF hc D.K_pos hsafe hs hps hx
    (hy.trans (zero_mul _).symm) hz)
  rintro s' ⟨hf, hkeep, hval, hfr⟩
  refine ⟨hf, hkeep, fun a c => ?_⟩
  have hl := colIdx_lt c
  revert a
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have e : 0 + (((0 : Fin 2) : ℕ) * nC2 D + colIdx c) = colIdx c := by simp
    have h0 := hM 0 c
    rw [e] at h0
    rw [e, hfr _ (Or.inl (by omega)), h0]
    show _ = (setting D).E.σ k (Hk 0 c) - (if (0 : Fin 2) = 1 then (setting D).E.σ k (hk c) else 0)
    rw [if_neg (by decide), sub_zero]
    rfl
  · have e : 0 + (((1 : Fin 2) : ℕ) * nC2 D + colIdx c) = nC2 D + colIdx c := by simp
    show rv D.N D.K s' z.buf (0 + (((1 : Fin 2) : ℕ) * nC2 D + colIdx c)) = _
    rw [e, hval _ hl]
    try dsimp only
    rw [hxz, ← e, hM 1 c]
    have hw' := hw c
    simp only [zero_add] at hw' ⊢
    rw [hw']
    show _ = (setting D).E.σ k (Hk 1 c) - (if (1 : Fin 2) = 1 then (setting D).E.σ k (hk c) else 0)
    rw [if_pos rfl]
    rfl

include hc in
/-- `RAdd` of two rows, written at `oz`. -/
theorem rounds_radd {ps : List Size} {x y z : Ref} {ox oy oz : ℕ}
    (hsafe : Safe impl κ (.call ⟨RAdd, RAdd.tm⟩ ps [x, y] [z]) env) (hs : Fits impl κ env s)
    (hps : ps.map (·.eval κ env) = [nC2 D, D.N, D.K]) (hx : x.idx.eval κ env = ox * D.N)
    (hy : y.idx.eval κ env = oy * D.N) (hz : z.idx.eval κ env = oz * D.N)
    {u w : Col D.K → Rg D} (hu : ColAt D s x.buf ox u) (hw : ColAt D s y.buf oy w) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ z.buf → s'.lookup c = s.lookup c) ∧
      ColAt D s' z.buf oz (u + w) ∧
      ∀ p, (p + 1 ≤ oz ∨ oz + nC2 D ≤ p) → rv D.N D.K s' z.buf p = rv D.N D.K s z.buf p)
      (Node.run impl κ H (.call ⟨RAdd, RAdd.tm⟩ ps [x, y] [z]) env s) := by
  refine good_mono NF ?_ (radd_ring impl κ H NF hc D.K_pos hsafe hs hps hx hy hz)
  rintro s' ⟨hf, hkeep, hval, hfr⟩
  refine ⟨hf, hkeep, fun c => ?_, hfr⟩
  rw [hval _ (colIdx_lt c)]
  try dsimp only
  rw [hu, hw]
  rfl

end Run

end AdvancedCryptography.ExpLUT.Arch
