import SigabaNeoStd.Circuit.Run.Safe

/-! # Values of single-output calls, copies and loop invariants -/

namespace SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit

set_option linter.overlappingInstances false

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- **A call with one output**, with the value it writes. -/
theorem call1_vals {op : Op} {ps : List Size} {ins : List Ref} {out : Ref} {env : String → ℕ}
    {s : Store} (hsafe : Safe impl κ (.call op ps ins [out]) env) (hs : Fits impl κ env s)
    {Y : List ℕ}
    (hY : ∀ cs, op.component.meaning (ps.map (·.eval κ env))
          ((op.component.inputs.zip ins).map fun q => rdRef κ s env q.2
            (q.1.count.eval 0 (op.component.env (ps.map (·.eval κ env))))) cs = [Y]) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ out.buf → s'.lookup c = s.lookup c) ∧
      ∀ a, s.lookup out.buf = some a → s'.lookup out.buf = some (wr a (out.idx.eval κ env) Y))
      (Node.run impl κ H (.call op ps ins [out]) env s) := by
  refine good_mono NF ?_ (good_call_vals impl κ H NF hc hsafe hs (by simp))
  rintro s' ⟨hs', hk, cs, hv⟩
  refine ⟨hs', fun c hc => hk c (by simpa using hc), fun a ha => ?_⟩
  rw [hY cs] at hv
  obtain ⟨a', ha', h'⟩ := hv (out, Y) (by simp)
  rw [ha] at ha'; cases ha'; exact h'

include hc in
/-- **A copy**, with the value it writes. -/
theorem copy_vals {d src : Ref} {c : Size} {env : String → ℕ} {s : Store}
    (hsafe : Safe impl κ (.copy d src c) env) (hs : Fits impl κ env s) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ x, x ≠ d.buf → s'.lookup x = s.lookup x) ∧
      ∀ a, s.lookup d.buf = some a →
        s'.lookup d.buf = some (wr a (d.idx.eval κ env) (rdRef κ s env src (c.eval κ env))))
      (Node.run impl κ H (.copy d src c) env s) := by
  obtain ⟨b1, hb1, h1⟩ := (bufOK_iff _ _).mp hsafe
  obtain ⟨b2, hb2, hi1, hi2, hw⟩ := (bufOK_iff _ _).mp h1
  obtain ⟨a1, ha1, -, haw, hrd⟩ := readRef_fits impl κ (m := m) hs hb1 hi1
  obtain ⟨a2, ha2, hsz2, -⟩ := hs d.buf b2 hb2
  rw [Node.run_copy, hrd, LawfulFailure.pure_eq, pure_bind]
  have hl : d.idx.eval κ env + ((a1.toList.drop (src.idx.eval κ env)).take (c.eval κ env)).length ≤
      a2.size := by
    rw [hsz2]; exact le_trans (by simp) hi2
  have hw' : ∀ y ∈ (a1.toList.drop (src.idx.eval κ env)).take (c.eval κ env),
      y < 2 ^ b2.width.eval κ env := fun y hy =>
    lt_of_lt_of_le (haw y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
      (Nat.pow_le_pow_right (by norm_num) hw)
  rw [writeRef_eq impl κ ha2 hb2 hl hw', LawfulFailure.pure_eq]
  refine good_pure NF ⟨fits_put impl κ hs hb2 ha2 hl hw', fun x hx => lookup_put_ne' _ _ _ _ hx,
    fun a ha => ?_⟩
  rw [ha2] at ha; cases ha
  rw [lookup_put_self' s _ _ (by rw [ha2]; rfl)]
  simp [rdRef, ha1]

/-- **A loop with an indexed invariant.** -/
theorem good_loop {i : String} {n : Size} {b : Node} {env : String → ℕ} {s : Store}
    (I : ℕ → Store → Prop)
    (hstep : ∀ k < n.eval κ env, ∀ s, I k s → Good NF (I (k + 1)) (Node.run impl κ H b (bindVar env i k) s))
    (h0 : I 0 s) :
    Good NF (I (n.eval κ env)) (Node.run impl κ H (.loop i n b) env s) := by
  rw [Node.run_loop]
  suffices key : ∀ k ≤ n.eval κ env, Good NF (I k)
      ((List.range k).foldlM (fun s k => b.run impl κ H (bindVar env i k) s) s) from key _ le_rfl
  intro k
  induction k with
  | zero => intro _; simpa using good_pure NF h0
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldlM_append]
    refine good_bind NF (ih (by omega)) fun s' hs' => ?_
    simpa using hstep k (by omega) s' hs'

end Run

end SigabaNeo.Circuit.Run
