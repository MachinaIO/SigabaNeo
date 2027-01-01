import SigabaNeoStd.Encode.ListBlocks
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

open SigabaNeo.Encode
open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Matrix Dim
open AdvancedCryptography.PE.BranchingProgram

variable {D : Dims}

/-! ### Index arithmetic -/

theorem eval_nM4_eq : M4 D = 2 * C2 D := by simp only [M4, C2]; ring

/-! ### The `G⁻¹`-view of a buffer -/

/-- `G⁻¹(A)` at element `o` of buffer `b`, as `GInvT` writes it: entry `(x, ri)` at
`o + colIdx ri (2K) + colIdx x`. -/
def eval_GinvAt (s : Store) (b : String) (o : ℕ) (A : Matrix (Fin 2) (Col D.K) (Rg D)) : Prop :=
  ∀ ri x : Col D.K, rv D.N D.K s b (o + (colIdx ri * C2 D + colIdx x)) = (setting D).ginv A x ri

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- **`GInvT` on a matrix.** -/
theorem eval_gInvT {ps : List Size} {x z : Ref} {env : String → ℕ} {s : Store} {ox oz : ℕ}
    (hsafe : Safe impl κ (.call ⟨GInvT, GInvT.tm⟩ ps [x] [z]) env) (hs : Fits impl κ env s)
    (hps : ps.map (·.eval κ env) = [C2 D, D.N, D.K]) (hx : x.idx.eval κ env = ox * D.N)
    (hz : z.idx.eval κ env = oz * D.N) {A : Matrix (Fin 2) (Col D.K) (Rg D)}
    (hA : MatAt D s x.buf ox A) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ z.buf → s'.lookup c = s.lookup c) ∧
      eval_GinvAt s' z.buf oz A ∧
      ∀ p, (p + 1 ≤ oz ∨ oz + C2 D * C2 D ≤ p) → rv D.N D.K s' z.buf p = rv D.N D.K s z.buf p)
      (Node.run impl κ H (.call ⟨GInvT, GInvT.tm⟩ ps [x] [z]) env s) := by
  refine good_mono NF ?_ (gInvT_ring impl κ H NF hc D.K_pos hsafe hs hps hx hz)
  rintro s' ⟨hs', hk, hv, hp⟩
  refine ⟨hs', hk, fun ri x => ?_, fun p hp' => hp p hp'⟩
  have hq : colIdx ri * C2 D + colIdx x < C2 D * (2 * D.K) :=
    mul_add_lt_mul (colIdx_lt ri) (colIdx_lt x)
  rw [hv _ hq]
  beta_reduce
  rw [show 2 * D.K = C2 D from rfl, colOffset_div, colOffset_mod, colOffset_modK, colIdx_div, hA]
  exact (ginv_eq_binaryDigit D A x.1 x.2 ri).symm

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
