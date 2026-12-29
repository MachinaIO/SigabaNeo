import PE.ExpLUT.RunDecDigits
import PE.ExpLUT.RunDecState

/-!
# Helpers for the evaluation loop of `dec`

Generic facts used by `PE.ExpLUT.RunDecEval`: an index-dependent invariant for loops over
`List.range`, the reindexing of a sum over `range (2K · 2K)` along pairs of gadget columns, the
index arithmetic of `GInvT`, `MatMulT`, `ScaleG`, the `G⁻¹`-view of a buffer (`eval_GinvAt`),
and the ring lemma of `LutCoefs`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Matrix Dim
open AdvancedCryptography.PE.BranchingProgram

/-! ### Loops with an index-dependent invariant -/

theorem eval_good_range {m : Type → Type} [Monad m] [LawfulMonad m] (NF : NoFail m) {α : Type}
    (P : ℕ → α → Prop) (f : α → ℕ → m α) :
    ∀ (n : ℕ), (∀ k < n, ∀ a, P k a → Good NF (P (k + 1)) (f a k)) → ∀ a, P 0 a →
      Good NF (P n) ((List.range n).foldlM f a)
  | 0, _, a, ha => by simpa using good_pure NF ha
  | n + 1, h, a, ha => by
    rw [List.range_succ, List.foldlM_append]
    refine good_bind NF (eval_good_range NF P f n (fun k hk => h k (by omega)) a ha) fun b hb => ?_
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
    exact h n (by omega) b hb

/-! ### Sums -/

theorem eval_sum_range_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (b : ℕ) :
    ∀ a : ℕ, ∑ c ∈ Finset.range (a * b), f c =
      ∑ u ∈ Finset.range a, ∑ v ∈ Finset.range b, f (u * b + v)
  | 0 => by simp
  | a + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, eval_sum_range_mul f b a, Finset.sum_range_succ]

variable {D : Dims}

/-- Reindexing a sum over `range (2K · 2K)` along pairs of gadget columns. -/
theorem eval_sum_col2 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ c ∈ Finset.range (nC2 D * nC2 D), f c =
      ∑ ri : Col D.K, ∑ x : Col D.K, f (colIdx ri * nC2 D + colIdx x) := by
  rw [eval_sum_range_mul]
  refine (sum_col_eq_range (D := D) _ _ fun ri => ?_).symm
  exact (sum_col_eq_range (D := D) _ _ fun x => rfl).symm

/-! ### Index arithmetic -/

theorem eval_colIdx_div (c : Col D.K) : colIdx c / D.K = c.1 := by
  have := D.K_pos
  simp only [colIdx]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ this, Nat.div_eq_of_lt c.2.isLt, Nat.zero_add]

theorem eval_colIdx_mod (c : Col D.K) : colIdx c % D.K = c.2 := by
  simp only [colIdx]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.2.isLt]

theorem eval_q_div (u : ℕ) (x : Col D.K) : (u * nC2 D + colIdx x) / nC2 D = u := by
  have h := colIdx_lt x
  have : 0 < nC2 D := by have := D.K_pos; simp only [nC2]; omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ this, Nat.div_eq_of_lt h, Nat.zero_add]

theorem eval_q_mod (u : ℕ) (x : Col D.K) : (u * nC2 D + colIdx x) % nC2 D = colIdx x := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (colIdx_lt x)]

theorem eval_q_modK (u : ℕ) (x : Col D.K) : (u * nC2 D + colIdx x) % D.K = x.2 := by
  have : u * nC2 D = (2 * u) * D.K := by simp only [nC2]; ring
  rw [this, Nat.add_comm, Nat.add_mul_mod_self_right, eval_colIdx_mod]

theorem eval_mat_lt (a : Fin 2) (c : Col D.K) : (a : ℕ) * nC2 D + colIdx c < nM4 D := by
  have := mul_add_lt_mul a.isLt (colIdx_lt c); simp only [nM4, nC2] at this ⊢; omega

theorem eval_nC2_eq : nC2 D = 2 * D.K := rfl
theorem eval_nM4_eq : nM4 D = 2 * nC2 D := by simp only [nM4, nC2]; ring

/-! ### The `G⁻¹`-view of a buffer -/

/-- `G⁻¹(A)` at element `o` of buffer `b`, as `GInvT` writes it: entry `(x, ri)` at
`o + colIdx ri (2K) + colIdx x`. -/
def eval_GinvAt (s : Store) (b : String) (o : ℕ) (A : Matrix (Fin 2) (Col D.K) (Rg D)) : Prop :=
  ∀ ri x : Col D.K, rv D.N D.K s b (o + (colIdx ri * nC2 D + colIdx x)) = (setting D).ginv A x ri

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- **`GInvT` on a matrix.** -/
theorem eval_gInvT {ps : List Size} {x z : Ref} {env : String → ℕ} {s : Store} {ox oz : ℕ}
    (hsafe : Safe impl κ (.call ⟨GInvT, GInvT.tm⟩ ps [x] [z]) env) (hs : Fits impl κ env s)
    (hps : ps.map (·.eval κ env) = [nC2 D, D.N, D.K]) (hx : x.idx.eval κ env = ox * D.N)
    (hz : z.idx.eval κ env = oz * D.N) {A : Matrix (Fin 2) (Col D.K) (Rg D)}
    (hA : MatAt D s x.buf ox A) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ z.buf → s'.lookup c = s.lookup c) ∧
      eval_GinvAt s' z.buf oz A ∧
      ∀ p, (p + 1 ≤ oz ∨ oz + nC2 D * nC2 D ≤ p) → rv D.N D.K s' z.buf p = rv D.N D.K s z.buf p)
      (Node.run impl κ H (.call ⟨GInvT, GInvT.tm⟩ ps [x] [z]) env s) := by
  refine good_mono NF ?_ (gInvT_ring impl κ H NF hc D.K_pos hsafe hs hps hx hz)
  rintro s' ⟨hs', hk, hv, hp⟩
  refine ⟨hs', hk, fun ri x => ?_, fun p hp' => hp p hp'⟩
  have hq : colIdx ri * nC2 D + colIdx x < nC2 D * (2 * D.K) :=
    mul_add_lt_mul (colIdx_lt ri) (colIdx_lt x)
  rw [hv _ hq]
  beta_reduce
  rw [show 2 * D.K = nC2 D from rfl, eval_q_div, eval_q_mod, eval_q_modK, eval_colIdx_div, hA]
  exact (ginv_eq_binaryDigit D A x.1 x.2 ri).symm

include hc in
/-- The two digit rows for each column give the transposed matrix at offset zero. -/
theorem eval_digitRows {x z : String} {env : String → ℕ} {s : Store}
    (hsafe : Safe impl κ (digitRows x z) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K) (hC2 : env "C2" = nC2 D)
    (sep : x ≠ z) {A : Matrix (Fin 2) (Col D.K) (Rg D)} (hA : MatAt D s x 0 A) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ z → s'.lookup c = s.lookup c) ∧
      eval_GinvAt s' z 0 A ∧
      ∀ p, nC2 D * nC2 D ≤ p → rv D.N D.K s' z p = rv D.N D.K s z p)
      (Node.run impl κ H (digitRows x z) env s) := by
  refine good_mono NF ?_ (DecDigits.ringResult impl κ H NF hc hsafe hs hN hK hC2 D.K_pos sep)
  rintro s' ⟨hs', hk, hv, hp⟩
  refine ⟨hs', hk, fun ri j => ?_, fun p h => hp p (.inr (by rw [zero_add]; exact h))⟩
  have hq : colIdx ri * nC2 D + colIdx j < nC2 D * (2 * D.K) :=
    mul_add_lt_mul (colIdx_lt ri) (colIdx_lt j)
  rw [hv _ hq]
  beta_reduce
  rw [show 2 * D.K = nC2 D from rfl, eval_q_div, eval_q_mod, eval_q_modK, eval_colIdx_div, hA]
  exact (ginv_eq_binaryDigit D A j.1 j.2 ri).symm

/-! ### `LutCoefs` -/

theorem eval_lutc_congr {N K b : ℕ} {c c' : ℕ → RR N K} (h : ∀ u < 2 ^ b, c u = c' u) (j : ℕ) :
    lutc N K b c j = lutc N K b c' j := by
  unfold lutc
  congr 1
  exact Finset.sum_congr rfl fun u hu => by rw [h u (Finset.mem_range.mp hu)]

theorem eval_headD_take_drop (l : List ℕ) (i : ℕ) : ((l.drop i).take 1).headD 0 = l.getD i 0 := by
  rcases h : l.drop i with _ | ⟨a, t⟩
  · have : l.length ≤ i := by simpa using h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]
  · have := getD_drop' l i 0
    rw [h] at this
    simpa using this

include hc in
/-- **`LutCoefs`**: the coefficients of the table read at element `ox` of `x`, in the mode read at
element `oy` of `y`. -/
theorem eval_lutCoefs {ps : List Size} {x y z : Ref} {env : String → ℕ} {s : Store}
    {N K b ox oy oz : ℕ} (hK : 0 < K)
    (hsafe : Safe impl κ (.call ⟨LutCoefs, LutCoefs.tm⟩ ps [x, y] [z]) env) (hs : Fits impl κ env s)
    (hps : ps.map (·.eval κ env) = [N, K, b, b]) (hx : x.idx.eval κ env = ox)
    (hy : y.idx.eval κ env = oy) (hz : z.idx.eval κ env = oz * N) :
    Good NF (fun s' => Fits impl κ env s' ∧ RingOut N K s s' z.buf oz (2 ^ b)
      (fun j => if ((s.lookup y.buf).getD #[]).toList.getD oy 0 = 0 then
          lutc N K b (fun u => monoX N ^ ((s.lookup x.buf).getD #[]).toList.getD (ox + u) 0) j
        else lutc N K b (fun u => ((((s.lookup x.buf).getD #[]).toList.getD (ox + u) 0 : ℕ) : RR N K)) j))
      (Node.run impl κ H (.call ⟨LutCoefs, LutCoefs.tm⟩ ps [x, y] [z]) env s) := by
  refine ring_call impl κ H NF hc hsafe hs hK _ (fun cs => ?_) hz
  rw [hps]
  have hrd : (LutCoefs.inputs.zip [x, y]).map (fun q => rdRef κ s env q.2
      (q.1.count.eval 0 (LutCoefs.env [N, K, b, b]))) =
        [rdRef κ s env x (2 ^ b), rdRef κ s env y 1] := by
    simp only [LutCoefs, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
      Size.eval, Component.env, lookup_cons_ite]
    simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]
  change LutCoefs.meaning _ _ cs = _
  rw [hrd]
  change [rlist N K (2 ^ b) fun j =>
      if (rdRef κ s env y 1).headD 0 = 0 then
        lutc N K b (fun i => monoX N ^ (rdRef κ s env x (2 ^ b)).getD i 0) j
      else lutc N K b (fun i => (((rdRef κ s env x (2 ^ b)).getD i 0 : ℕ) : RR N K)) j] = _
  have hm : (rdRef κ s env y 1).headD 0 = ((s.lookup y.buf).getD #[]).toList.getD oy 0 := by
    rw [rdRef, hy, eval_headD_take_drop]
  have hL : ∀ u < 2 ^ b, (rdRef κ s env x (2 ^ b)).getD u 0 =
      ((s.lookup x.buf).getD #[]).toList.getD (ox + u) 0 := by
    intro u hu
    rw [rdRef, hx, getD_take' _ _ _ hu, getD_drop']
  rw [hm]
  refine congrArg (fun l => [l]) (rlist_congr fun j _ => ?_)
  split_ifs
  · exact eval_lutc_congr (fun u hu => by rw [hL u hu]; rfl) j
  · exact eval_lutc_congr (fun u hu => by rw [hL u hu]) j

end Run

end AdvancedCryptography.ExpLUT.Arch
