import PE.ExpLUT.RunEncNodes

/-!
# Running `enc`: one lemma per Component

The meanings of the Components of `enc` on buffers of ring elements (`meaning_*`), and the run of each
node in the form `Out` (`out_*`): the run is `pure s'` for a store `s'` whose buffers of ring
elements hold the updated contents and whose other buffers are unchanged. `ex_out` chains a node
before the rest of a sequence, `ex_loop` runs a loop with an invariant.
-/

set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

variable (D : Dims)

/-! ### Meanings -/

section Meanings

variable (cs : List Bool)

theorem meaning_RAdd (n : ℕ) (f0 f1 : ℕ → Rg D) :
    RAdd.meaning [n, D.N, D.K] [rlist D.N D.K n f0, rlist D.N D.K n f1] cs =
      [rlist D.N D.K n fun r => f0 r + f1 r] := by
  show [rlist D.N D.K n fun r => relems D.N D.K (rlist D.N D.K n f0) r +
    relems D.N D.K (rlist D.N D.K n f1) r] = _
  congr 1
  exact rlist_congr fun r hr => by rw [relems_rlist D f0 hr, relems_rlist D f1 hr]

theorem meaning_RSub (n : ℕ) (f0 f1 : ℕ → Rg D) :
    RSub.meaning [n, D.N, D.K] [rlist D.N D.K n f0, rlist D.N D.K n f1] cs =
      [rlist D.N D.K n fun r => f0 r - f1 r] := by
  show [rlist D.N D.K n fun r => relems D.N D.K (rlist D.N D.K n f0) r -
    relems D.N D.K (rlist D.N D.K n f1) r] = _
  congr 1
  exact rlist_congr fun r hr => by rw [relems_rlist D f0 hr, relems_rlist D f1 hr]

theorem meaning_VecMat (m n : ℕ) (f0 f1 : ℕ → Rg D) :
    VecMat.meaning [m, n, D.N, D.K] [rlist D.N D.K m f0, rlist D.N D.K (m * n) f1] cs =
      [rlist D.N D.K n fun c => ∑ a ∈ Finset.range m, f0 a * f1 (a * n + c)] := by
  show [rlist D.N D.K n fun c => ∑ a ∈ Finset.range m,
    relems D.N D.K (rlist D.N D.K m f0) a * relems D.N D.K (rlist D.N D.K (m * n) f1) (a * n + c)] = _
  congr 1
  refine rlist_congr fun c hc => Finset.sum_congr rfl fun a ha => ?_
  have ha' := Finset.mem_range.mp ha
  have : a * n + c < m * n := by nlinarith
  rw [relems_rlist D f0 ha', relems_rlist D f1 this]

theorem meaning_Aut (n W j neg : ℕ) (f0 : ℕ → Rg D) :
    Aut.meaning [n, D.N, D.K, W, j, neg] [rlist D.N D.K n f0] cs =
      [rlist D.N D.K n fun r => sigmaE D.N D.K W (expOf W j neg) (f0 r)] := by
  show [rlist D.N D.K n fun r => sigmaE D.N D.K W (expOf W j neg)
    (relems D.N D.K (rlist D.N D.K n f0) r)] = _
  congr 1
  exact rlist_congr fun r hr => by rw [relems_rlist D f0 hr]

theorem div_two_K_lt {q n : ℕ} (h : q < n * (2 * D.K)) : q / (2 * D.K) < n :=
  (Nat.div_lt_iff_lt_mul (by have := D.K_pos; omega)).mpr h

theorem mod_div_K_lt (q : ℕ) : q % (2 * D.K) / D.K < 2 :=
  (Nat.div_lt_iff_lt_mul D.K_pos).mpr (Nat.mod_lt _ (by have := D.K_pos; omega))

theorem meaning_GInvT (n : ℕ) (f0 : ℕ → Rg D) :
    GInvT.meaning [n, D.N, D.K] [rlist D.N D.K (2 * n) f0] cs =
      [rlist D.N D.K (n * (2 * D.K)) fun q =>
        binaryDigit (f0 (q % (2 * D.K) / D.K * n + q / (2 * D.K))) (q % D.K)] := by
  show [rlist D.N D.K (n * (2 * D.K)) fun q => binaryDigit
    (relems D.N D.K (rlist D.N D.K (2 * n) f0) (q % (2 * D.K) / D.K * n + q / (2 * D.K))) (q % D.K)] = _
  congr 1
  refine rlist_congr fun q hq => ?_
  have h1 := div_two_K_lt D hq
  have h2 := mod_div_K_lt D q
  have : q % (2 * D.K) / D.K * n + q / (2 * D.K) < 2 * n := by
    have : q % (2 * D.K) / D.K * n ≤ 1 * n := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [relems_rlist D f0 this]

theorem meaning_ScaleG (m : ℕ) (f0 f1 : ℕ → Rg D) :
    ScaleG.meaning [m, D.N, D.K] [rlist D.N D.K m f0, rlist D.N D.K 2 f1] cs =
      [rlist D.N D.K (m * (2 * D.K)) fun q =>
        f0 (q / (2 * D.K)) * f1 (q % (2 * D.K) / D.K) * gad D.N D.K (q % D.K)] := by
  show [rlist D.N D.K (m * (2 * D.K)) fun q =>
    relems D.N D.K (rlist D.N D.K m f0) (q / (2 * D.K)) *
      relems D.N D.K (rlist D.N D.K 2 f1) (q % (2 * D.K) / D.K) * gad D.N D.K (q % D.K)] = _
  refine congrArg (fun l => [l]) (rlist_congr fun q hq => ?_)
  rw [relems_rlist D f0 (div_two_K_lt D hq), relems_rlist D f1 (mod_div_K_lt D q)]

end Meanings

/-! ### Runs of nodes -/

section Out

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (κ S : ℕ) (H : Handler m) (hH0 : H.coins 0 = pure [])

/-- **The run of a node** is `pure s'`, `s'` holds `σ'` in its buffers of ring elements and keeps
the other buffers. -/
def Out (n : Node) (env : String → ℕ) (s : Store) (σ' : RB → ℕ → Rg D) : Prop :=
  ∃ s', (Node.run (explutCircuit S) κ H n env s : m Store) = pure s' ∧ Rep D κ s' σ' ∧
    ∀ x, (∀ b : RB, b.name ≠ x) → s'.lookup x = s.lookup x

variable {D κ S H}

theorem out_of_put {n : Node} {env : String → ℕ} {s : Store} {σ : RB → ℕ → Rg D} {bo : RB}
    {f : ℕ → Rg D} (hrep : Rep D κ s σ)
    (h : (Node.run (explutCircuit S) κ H n env s : m Store) =
      pure (s.put bo.name (rlist D.N D.K (bo.len D κ) f).toArray)) :
    Out D κ S H n env s (Function.update σ bo f) :=
  ⟨_, h, rep_put hrep bo f, fun _ hx => lookup_put_ring bo _ hx⟩

/-- **A node, then the rest of a sequence.** -/
theorem ex_out {n : Node} {ns : List Node} {env : String → ℕ} {s : Store}
    {σ' : RB → ℕ → Rg D} {Q : Store → Prop} (h : Out D κ S H n env s σ')
    (k : ∀ s', Rep D κ s' σ' → (∀ x, (∀ b : RB, b.name ≠ x) → s'.lookup x = s.lookup x) →
      ∃ s'', (Node.runAll (explutCircuit S) κ H ns env s' : m Store) = pure s'' ∧ Q s'') :
    ∃ s'', (Node.runAll (explutCircuit S) κ H (n :: ns) env s : m Store) = pure s'' ∧ Q s'' := by
  obtain ⟨s', h1, h2, h3⟩ := h
  obtain ⟨s'', h4, h5⟩ := k s' h2 h3
  exact ⟨s'', by simp only [Node.runAll_cons, h1, LawfulFailure.pure_eq, pure_bind, h4], h5⟩

/-- The end of a sequence. -/
theorem ex_nil {env : String → ℕ} {s : Store} {Q : Store → Prop} (h : Q s) :
    ∃ s'', (Node.runAll (explutCircuit S) κ H [] env s : m Store) = pure s'' ∧ Q s'' :=
  ⟨s, by simp only [Node.runAll_nil, LawfulFailure.pure_eq], h⟩

/-- **A loop** with an invariant. -/
theorem ex_loop {i : String} {sz : Size} {body : Node} {env : String → ℕ} {I : ℕ → Store → Prop}
    {s : Store} (h0 : I 0 s)
    (hstep : ∀ k < sz.eval κ env, ∀ s, I k s →
      ∃ s', (Node.run (explutCircuit S) κ H body (bindVar env i k) s : m Store) = pure s' ∧ I (k + 1) s') :
    ∃ s', (Node.run (explutCircuit S) κ H (.loop i sz body) env s : m Store) = pure s' ∧
      I (sz.eval κ env) s' := by
  rw [Node.run_loop]
  generalize sz.eval κ env = n at hstep ⊢
  induction n with
  | zero => exact ⟨s, by simp only [List.range_zero, List.foldlM_nil, LawfulFailure.pure_eq], h0⟩
  | succ n ih =>
    obtain ⟨s1, h1, i1⟩ := ih fun k hk => hstep k (by omega)
    obtain ⟨s2, h2, i2⟩ := hstep n (by omega) s1 i1
    refine ⟨s2, ?_, i2⟩
    simp only [List.range_succ, List.foldlM_append, h1, LawfulFailure.pure_eq, pure_bind,
      List.foldlM_cons, h2, List.foldlM_nil, bind_pure]

/-- A sequence node runs its list. -/
theorem ex_seq {ns : List Node} {env : String → ℕ} {s : Store} {Q : Store → Prop}
    (h : ∃ s', (Node.runAll (explutCircuit S) κ H ns env s : m Store) = pure s' ∧ Q s') :
    ∃ s', (Node.run (explutCircuit S) κ H (.seq ns) env s : m Store) = pure s' ∧ Q s' := by
  rw [Node.run_seq]; exact h

variable {env : String → ℕ} {ps : List Size} {b0 b1 bo : RB} {i0 i1 io : Index}
  {o0 o1 oo : ℕ} {s : Store} {σ : RB → ℕ → Rg D}

include hH0 in
theorem out_RAdd {n : ℕ} (f0 f1 : ℕ → Rg D) (hrep : Rep D κ s σ)
    (hps : pvOf κ env ps = [n, D.N, D.K]) (hK : env "K" = D.K)
    (hi0 : i0.eval κ env = o0 * D.N) (hb0 : o0 + n ≤ b0.len D κ)
    (hi1 : i1.eval κ env = o1 * D.N) (hb1 : o1 + n ≤ b1.len D κ)
    (hio : io.eval κ env = oo * D.N) (hbo : oo + n ≤ bo.len D κ)
    (hf0 : ∀ r < n, σ b0 (o0 + r) = f0 r) (hf1 : ∀ r < n, σ b1 (o1 + r) = f1 r) :
    Out D κ S H (.call ⟨RAdd, RAdd.tm⟩ ps [{ buf := b0.name, idx := i0 }, { buf := b1.name, idx := i1 }]
        [{ buf := bo.name, idx := io }]) env s
      (Function.update σ bo (upd (σ bo) oo n fun r => f0 r + f1 r)) :=
  out_of_put hrep (rcall2 S H hH0 hrep rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl)
    (by rw [hps]; rfl) (by rw [hps]; rfl) (fun _ => rfl) (by rw [hps]; rfl)
    (fun cs => by rw [hps, rlist_congr hf0, rlist_congr hf1]; exact meaning_RAdd D cs n f0 f1)
    hi0 hb0 hi1 hb1 hio hbo hK)

include hH0 in
theorem out_RSub {n : ℕ} (f0 f1 : ℕ → Rg D) (hrep : Rep D κ s σ)
    (hps : pvOf κ env ps = [n, D.N, D.K]) (hK : env "K" = D.K)
    (hi0 : i0.eval κ env = o0 * D.N) (hb0 : o0 + n ≤ b0.len D κ)
    (hi1 : i1.eval κ env = o1 * D.N) (hb1 : o1 + n ≤ b1.len D κ)
    (hio : io.eval κ env = oo * D.N) (hbo : oo + n ≤ bo.len D κ)
    (hf0 : ∀ r < n, σ b0 (o0 + r) = f0 r) (hf1 : ∀ r < n, σ b1 (o1 + r) = f1 r) :
    Out D κ S H (.call ⟨RSub, RSub.tm⟩ ps [{ buf := b0.name, idx := i0 }, { buf := b1.name, idx := i1 }]
        [{ buf := bo.name, idx := io }]) env s
      (Function.update σ bo (upd (σ bo) oo n fun r => f0 r - f1 r)) :=
  out_of_put hrep (rcall2 S H hH0 hrep rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl)
    (by rw [hps]; rfl) (by rw [hps]; rfl) (fun _ => rfl) (by rw [hps]; rfl)
    (fun cs => by rw [hps, rlist_congr hf0, rlist_congr hf1]; exact meaning_RSub D cs n f0 f1)
    hi0 hb0 hi1 hb1 hio hbo hK)

include hH0 in
theorem out_VecMat {mm n : ℕ} (f0 f1 : ℕ → Rg D) (hrep : Rep D κ s σ)
    (hps : pvOf κ env ps = [mm, n, D.N, D.K]) (hK : env "K" = D.K)
    (hi0 : i0.eval κ env = o0 * D.N) (hb0 : o0 + mm ≤ b0.len D κ)
    (hi1 : i1.eval κ env = o1 * D.N) (hb1 : o1 + mm * n ≤ b1.len D κ)
    (hio : io.eval κ env = oo * D.N) (hbo : oo + n ≤ bo.len D κ)
    (hf0 : ∀ r < mm, σ b0 (o0 + r) = f0 r) (hf1 : ∀ r < mm * n, σ b1 (o1 + r) = f1 r) :
    Out D κ S H (.call ⟨VecMat, VecMat.tm⟩ ps [{ buf := b0.name, idx := i0 }, { buf := b1.name, idx := i1 }]
        [{ buf := bo.name, idx := io }]) env s
      (Function.update σ bo (upd (σ bo) oo n fun c => ∑ a ∈ Finset.range mm, f0 a * f1 (a * n + c))) :=
  out_of_put hrep (rcall2 S H hH0 hrep rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl)
    (by rw [hps]; rfl) (by rw [hps]; rfl) (fun _ => rfl) (by rw [hps]; rfl)
    (fun cs => by rw [hps, rlist_congr hf0, rlist_congr hf1]; exact meaning_VecMat D cs mm n f0 f1)
    hi0 hb0 hi1 hb1 hio hbo hK)

include hH0 in
theorem out_ScaleG {mm : ℕ} (f0 f1 : ℕ → Rg D) (hrep : Rep D κ s σ)
    (hps : pvOf κ env ps = [mm, D.N, D.K]) (hK : env "K" = D.K)
    (hi0 : i0.eval κ env = o0 * D.N) (hb0 : o0 + mm ≤ b0.len D κ)
    (hi1 : i1.eval κ env = o1 * D.N) (hb1 : o1 + 2 ≤ b1.len D κ)
    (hio : io.eval κ env = oo * D.N) (hbo : oo + mm * (2 * D.K) ≤ bo.len D κ)
    (hf0 : ∀ r < mm, σ b0 (o0 + r) = f0 r) (hf1 : ∀ r < 2, σ b1 (o1 + r) = f1 r) :
    Out D κ S H (.call ⟨ScaleG, ScaleG.tm⟩ ps [{ buf := b0.name, idx := i0 }, { buf := b1.name, idx := i1 }]
        [{ buf := bo.name, idx := io }]) env s
      (Function.update σ bo (upd (σ bo) oo (mm * (2 * D.K)) fun q =>
        f0 (q / (2 * D.K)) * f1 (q % (2 * D.K) / D.K) * gad D.N D.K (q % D.K))) :=
  out_of_put hrep (rcall2 S H hH0 hrep rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl)
    (by rw [hps]; rfl) (by rw [hps]; rfl) (fun _ => rfl) (by rw [hps]; rfl)
    (fun cs => by rw [hps, rlist_congr hf0, rlist_congr hf1]; exact meaning_ScaleG D cs mm f0 f1)
    hi0 hb0 hi1 hb1 hio hbo hK)

include hH0 in
theorem out_Aut {n W j neg : ℕ} (f0 : ℕ → Rg D) (hrep : Rep D κ s σ)
    (hps : pvOf κ env ps = [n, D.N, D.K, W, j, neg]) (hK : env "K" = D.K)
    (hi0 : i0.eval κ env = o0 * D.N) (hb0 : o0 + n ≤ b0.len D κ)
    (hio : io.eval κ env = oo * D.N) (hbo : oo + n ≤ bo.len D κ)
    (hf0 : ∀ r < n, σ b0 (o0 + r) = f0 r) :
    Out D κ S H (.call ⟨Aut, Aut.tm⟩ ps [{ buf := b0.name, idx := i0 }]
        [{ buf := bo.name, idx := io }]) env s
      (Function.update σ bo (upd (σ bo) oo n fun r => sigmaE D.N D.K W (expOf W j neg) (f0 r))) :=
  out_of_put hrep (rcall1 S H hH0 hrep rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl)
    (fun _ => rfl) (by rw [hps]; rfl)
    (fun cs => by rw [hps, rlist_congr hf0]; exact meaning_Aut D cs n W j neg f0)
    hi0 hb0 hio hbo hK)

include hH0 in
theorem out_GInvT {n : ℕ} (f0 : ℕ → Rg D) (hrep : Rep D κ s σ)
    (hps : pvOf κ env ps = [n, D.N, D.K]) (hK : env "K" = D.K)
    (hi0 : i0.eval κ env = o0 * D.N) (hb0 : o0 + 2 * n ≤ b0.len D κ)
    (hio : io.eval κ env = oo * D.N) (hbo : oo + n * (2 * D.K) ≤ bo.len D κ)
    (hf0 : ∀ r < 2 * n, σ b0 (o0 + r) = f0 r) :
    Out D κ S H (.call ⟨GInvT, GInvT.tm⟩ ps [{ buf := b0.name, idx := i0 }]
        [{ buf := bo.name, idx := io }]) env s
      (Function.update σ bo (upd (σ bo) oo (n * (2 * D.K)) fun q =>
        binaryDigit (f0 (q % (2 * D.K) / D.K * n + q / (2 * D.K))) (q % D.K))) :=
  out_of_put hrep (rcall1 S H hH0 hrep rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl)
    (fun _ => rfl) (by rw [hps]; rfl)
    (fun cs => by rw [hps, rlist_congr hf0]; exact meaning_GInvT D cs n f0)
    hi0 hb0 hio hbo hK)

theorem out_copy {c : Size} {n : ℕ} (f0 : ℕ → Rg D) (hrep : Rep D κ s σ)
    (hc : c.eval κ env = n * D.N) (hK : env "K" = D.K)
    (hi0 : i0.eval κ env = o0 * D.N) (hb0 : o0 + n ≤ b0.len D κ)
    (hio : io.eval κ env = oo * D.N) (hbo : oo + n ≤ bo.len D κ)
    (hf0 : ∀ r < n, σ b0 (o0 + r) = f0 r) :
    Out D κ S H (.copy { buf := bo.name, idx := io } { buf := b0.name, idx := i0 } c) env s
      (Function.update σ bo (upd (σ bo) oo n f0)) := by
  have h := out_of_put (bo := bo) hrep (rcopy S H hrep hc hi0 hb0 hio hbo hK)
  obtain ⟨s', h1, h2, h3⟩ := h
  refine ⟨s', h1, rep_congr h2 fun b r hr => ?_, h3⟩
  by_cases hb : b = bo
  · subst hb
    simp only [Function.update_self, upd]
    split_ifs with h
    · exact hf0 _ (by omega)
    · rfl
  · simp only [Function.update_of_ne hb]

end Out

end AdvancedCryptography.ExpLUT.Arch.EncRun
