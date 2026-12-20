import SigabaNeoDSL.Vocab.Spec

/-!
# Lemmas for provers

**Inputs chosen by the adversary (docs/DSL.md, §4.4).** A correctness requirement is a winning
game that starts by receiving the inputs and then never talks to the adversary again. For such a
game, a statistical bound holds as soon as it holds for every input separately:
`PrWinsLe.of_forall_inputs`. The rest of the script after the `receive` must be **closed**
(`Prog.Closed`: only sampling, `send`, `require`, log reads and an end).

The proof follows the run of the adversary: until its first message the challenger's state is the
pending `receive`; the first message (or the output, if it halts first) runs the rest of the script
to its end, after which the state never changes. So the end of the script is a mixture, over the
adversary's first message, of the ends of the rest.

**Unfolding scripts.** `Prog.advance_draw`, `Prog.advance_give` and `Prog.advance_done` unfold the
run of a script up to its first `receive`, so that the law of an assumption's instance
(`Prog.instanceLaw`) can be computed by `simp`.
-/

namespace SigabaNeo.DSL

open Cslib

namespace Prog

variable {α : Type}

/-- A closed script never waits for the adversary and declares or closes no oracle: it may only
sample, send, read logs, `require` and end. -/
def Closed : Prog α → Prop
  | .done _ => True
  | .lose => True
  | .fault => True
  | .ignore => True
  | .sample _ k => ∀ w, Closed (k w)
  | .send _ k => Closed k
  | .log _ k => ∀ l, Closed (k l)
  | .require _ k => Closed k
  | _ => False

/-- A closed script runs to its end without stopping, as it would after the adversary halts. -/
theorem advance_of_closed {p : Prog α} (hp : p.Closed) (c : Ctx) (o : Word) :
    (advance p c).map (fun r => r.2) = drain p o c := by
  induction p generalizing c with
  | done a => simp [advance, drain, PMF.pure_map]
  | lose => simp [advance, drain, PMF.pure_map]
  | fault => simp [advance, drain, PMF.pure_map]
  | ignore => simp [advance, drain, PMF.pure_map]
  | sample D k ih =>
    simp only [advance, drain, PMF.map_bind]
    exact congrArg _ (funext fun w => ih w (hp w) c)
  | send w k ih =>
    simp only [advance, drain, PMF.map_comp]
    exact ih hp c
  | log i k ih => exact ih _ (hp _) c
  | require P k ih =>
    by_cases hP : P
    · simp only [advance, drain, hP, ite_true]
      exact ih hp c
    · simp [advance, drain, hP, PMF.pure_map]
  | receive => exact hp.elim
  | oracle => exact hp.elim
  | close => exact hp.elim

/-- The end of a closed script is an end (no pending `receive`) and declares no oracle. -/
theorem drain_closed_support {p : Prog α} (hp : p.Closed) (c : Ctx) (o : Word) :
    ∀ e ∈ (drain p o c).support, (∀ k, e.1 ≠ .receive k) ∧ e.2.oracles = c.oracles := by
  induction p generalizing c with
  | done a => intro e he; simp [drain] at he; subst he; exact ⟨fun _ h => (by cases h), rfl⟩
  | lose => intro e he; simp [drain] at he; subst he; exact ⟨fun _ h => (by cases h), rfl⟩
  | fault => intro e he; simp [drain] at he; subst he; exact ⟨fun _ h => (by cases h), rfl⟩
  | ignore => intro e he; simp [drain] at he; subst he; exact ⟨fun _ h => (by cases h), rfl⟩
  | sample D k ih =>
    intro e he
    simp only [drain, PMF.mem_support_bind_iff] at he
    obtain ⟨w, -, hw⟩ := he
    exact ih w (hp w) c e hw
  | log i k ih => exact ih _ (hp _) c
  | require P k ih =>
    intro e he
    by_cases hP : P
    · simp only [drain, hP, ite_true] at he
      exact ih hp c e he
    · simp [drain, hP] at he
      subst he
      exact ⟨fun _ h => (by cases h), rfl⟩
  | send w k ih => exact ih hp c
  | receive => exact hp.elim
  | oracle => exact hp.elim
  | close => exact hp.elim

end Prog

section Pending

variable {α : Type}

/-- A state in which the challenger has finished and has no oracle: it answers everything with
the empty word and never changes. -/
def GameState.Inert (s : GameState α) : Prop := (∀ k, s.cont ≠ .receive k) ∧ s.ctx.oracles = []

theorem handler_inert {ops : ℕ} {s : GameState α} (hs : s.Inert) (q : Fin ops × Word) :
    handler q s = PMF.pure ([], s) := by
  unfold handler
  split
  · rcases s with ⟨cont, ctx⟩
    cases cont <;> first | rfl | exact absurd rfl (hs.1 _)
  · unfold answerOracle
    rw [hs.2]
    rfl

/-- A message the pending `receive` ignores is answered with the empty word. -/
theorem handler_receive_ignore {ops : ℕ} {q : Fin ops × Word} (h0 : q.1.val = 0)
    {k : Word → Prog α} (hk : k q.2 = .ignore) (c : Ctx) :
    handler q (⟨.receive k, c⟩ : GameState α) = PMF.pure ([], ⟨.receive k, c⟩) := by
  simp only [handler, h0, ite_true, hk]

/-- A message the pending `receive` takes runs the script to its next `receive` or its end. -/
theorem handler_receive {ops : ℕ} {q : Fin ops × Word} (h0 : q.1.val = 0)
    {k : Word → Prog α} (hk : k q.2 ≠ .ignore) (c : Ctx) :
    handler q (⟨.receive k, c⟩ : GameState α) =
      (Prog.advance (k q.2) c).map fun r => (Prog.instanceWord r.1, ⟨r.2.1, r.2.2⟩) := by
  simp only [handler, h0, ite_true]
  all_goals generalize k q.2 = p at hk ⊢
  all_goals cases p <;> first | exact absurd rfl hk | rfl

/-- Two laws bound by functions that agree on the support. -/
theorem PMF.bind_congr_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(PMF.apply_eq_zero_iff p a).mpr ha]

/-- From an inert state, the state never changes. -/
theorem runWith_inert {ops : ℕ} {s : GameState α} (hs : s.Inert)
    (P : ProbOracleComp (fun _ : Fin ops × Word => Word) Word) :
    ∀ x ∈ (ProbOracleComp.runWith handler P s).support, x.2 = s := by
  induction P using ProbOracleComp.induction with
  | pure a => intro x hx; simp at hx; subst hx; rfl
  | sample_bind n cont ih =>
    intro x hx
    rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hx
    obtain ⟨i, -, hi⟩ := hx
    exact ih i x hi
  | query_bind q cont ih =>
    intro x hx
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, handler_inert hs,
      PMF.pure_bind] at hx
    exact ih _ x hx

/-- The end of the script, after the adversary has halted with its output. -/
noncomputable def finState (x : Word × GameState α) : PMF (Prog α × Ctx) :=
  match x.2.cont with
  | .receive k => Prog.drain (k x.1) [] x.2.ctx
  | p => PMF.pure (p, x.2.ctx)

theorem finState_inert {s : GameState α} (hs : s.Inert) (o : Word) :
    finState (o, s) = PMF.pure (s.cont, s.ctx) := by
  rcases s with ⟨cont, ctx⟩
  cases cont <;> first | rfl | exact absurd rfl (hs.1 _)

/-- **A pending closed script.** The end of a script waiting at `receive k`, with `k w` closed and
no oracle, is a mixture over the adversary's first message `w` that `k` does not ignore of the ends
of `k w`; the mixture depends on the adversary and on the set of ignored messages only. -/
theorem mixture_of_pending' {ops : ℕ} (P : ProbOracleComp (fun _ : Fin ops × Word => Word) Word) :
    ∃ μ : (Word → Prop) → PMF Word, ∀ k : Word → Prog α, (∀ w, (k w).Closed) → ∀ c : Ctx,
      c.oracles = [] →
      (ProbOracleComp.runWith handler P (⟨.receive k, c⟩ : GameState α)).bind finState =
        (μ fun w => k w = .ignore).bind fun w => Prog.drain (k w) [] c := by
  classical
  induction P using ProbOracleComp.induction with
  | pure a => exact ⟨fun _ => PMF.pure a, fun k _ c _ => by simp [finState]⟩
  | sample_bind n cont ih =>
    choose μ hμ using ih
    refine ⟨fun ign => (ProbComp.eval (ProbComp.unifFin n)).bind fun i => μ i ign,
      fun k hk c hc => ?_⟩
    rw [ProbOracleComp.runWith_sample_bind, PMF.bind_bind, PMF.bind_bind]
    exact congrArg _ (funext fun i => hμ i k hk c hc)
  | query_bind q cont ih =>
    by_cases h0 : q.1.val = 0
    · obtain ⟨μ₀, hμ₀⟩ := ih []
      refine ⟨fun ign => if ign q.2 then μ₀ ign else PMF.pure q.2, fun k hk c hc => ?_⟩
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind]
      by_cases hig : k q.2 = .ignore
      · rw [handler_receive_ignore h0 hig, PMF.pure_bind]
        beta_reduce
        rw [if_pos hig]
        exact hμ₀ k hk c hc
      beta_reduce
      rw [if_neg hig, PMF.pure_bind, handler_receive h0 hig, PMF.bind_map]
      -- After the first message the script has ended and the state is inert.
      have hinert : ∀ r ∈ (Prog.advance (k q.2) c).support,
          (⟨r.2.1, r.2.2⟩ : GameState α).Inert := by
        intro r hr
        have he : r.2 ∈ (Prog.drain (k q.2) [] c).support := by
          rw [← Prog.advance_of_closed (hk q.2) c [], PMF.mem_support_map_iff]
          exact ⟨r, hr, rfl⟩
        have := Prog.drain_closed_support (hk q.2) c [] r.2 he
        exact ⟨this.1, this.2.trans hc⟩
      rw [PMF.bind_congr_support _ (g := fun r => PMF.pure (r.2.1, r.2.2))]
      · rw [← Prog.advance_of_closed (hk q.2) c []]
        simp only [PMF.map, Function.comp_def, Prod.mk.eta]
      · intro r hr
        have hs := hinert r hr
        simp only [Function.comp]
        rw [PMF.bind_congr_support _ (g := fun _ => PMF.pure (r.2.1, r.2.2)), PMF.bind_const]
        intro x hx
        have hx2 := runWith_inert hs _ x hx
        rcases x with ⟨o, s⟩
        simp only at hx2
        subst hx2
        exact finState_inert hs o
    · obtain ⟨μ, hμ⟩ := ih []
      refine ⟨μ, fun k hk c hc => ?_⟩
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind]
      have : handler (α := α) q (⟨.receive k, c⟩ : GameState α) =
          PMF.pure ([], ⟨.receive k, c⟩) := by
        simp only [handler, h0, ite_false]
        unfold answerOracle
        rw [hc]
        rfl
      rw [this, PMF.pure_bind]
      exact hμ k hk c hc

/-- The end of a script waiting at `receive k`, against any adversary, is a mixture over the
adversary's first message `w` of the ends of `k w`. -/
theorem mixture_of_pending {ops : ℕ} {k : Word → Prog α} (hk : ∀ w, (k w).Closed)
    (P : ProbOracleComp (fun _ : Fin ops × Word => Word) Word) :
    ∃ μ : PMF Word, (ProbOracleComp.runWith handler P (⟨.receive k, {}⟩ : GameState α)).bind
      finState = μ.bind fun w => Prog.drain (k w) [] {} := by
  obtain ⟨μ, hμ⟩ := mixture_of_pending' (α := α) P
  exact ⟨_, hμ k hk {} rfl⟩

/-- Running a script to its end is advancing it, then ending it at its first `receive`. -/
theorem drain_eq_advance_bind (p : Prog α) (o : Word) (c : Ctx) :
    Prog.drain p o c = (Prog.advance p c).bind fun r => finState (o, ⟨r.2.1, r.2.2⟩) := by
  induction p generalizing c with
  | done a => simp [Prog.drain, Prog.advance, finState]
  | lose => simp [Prog.drain, Prog.advance, finState]
  | fault => simp [Prog.drain, Prog.advance, finState]
  | ignore => simp [Prog.drain, Prog.advance, finState]
  | sample D k ih =>
    simp only [Prog.drain, Prog.advance, PMF.bind_bind]
    exact congrArg _ (funext fun w => ih w c)
  | send w k ih =>
    simp only [Prog.drain, Prog.advance, PMF.bind_map]
    exact ih c
  | receive k => simp [Prog.drain, Prog.advance, finState]
  | oracle m b k ih => exact ih _
  | close i k ih => exact ih _
  | log i k ih => exact ih _ c
  | require P k ih =>
    by_cases hP : P
    · simp only [Prog.drain, Prog.advance, hP, ite_true]
      exact ih c
    · simp [Prog.drain, Prog.advance, hP, finState]

/-- The end of a two-round script `receive k₁`, after the first message `w`, when the adversary
answers the words sent on the way with the law `ν`. -/
noncomputable def twoRoundEnd (k₁ : Word → Prog α) (w : Word)
    (ν : List Word → (Word → Prop) → PMF Word) : PMF (Prog α × Ctx) :=
  (Prog.advance (k₁ w) {}).bind fun r => match r.2.1 with
    | .receive k₂ => (ν r.1 fun x => k₂ x = .ignore).bind fun x => Prog.drain (k₂ x) [] r.2.2
    | p => PMF.pure (p, r.2.2)

/-- **Two rounds.** For a script `receive k₁` whose rest, after each first message, declares no
oracle and waits at most once more for a closed rest, the end of a run against any adversary is a
mixture over the first message `w` (that `k₁` does not ignore) and over a law `ν` of the second
message given the words sent in between (the adversary's view) and the messages the second
`receive` ignores. -/
theorem mixture_of_two_rounds {ops : ℕ} {k₁ : Word → Prog α}
    (hk₁ : ∀ w, ∀ r ∈ (Prog.advance (k₁ w) {}).support, r.2.2.oracles = [] ∧
      ∀ k₂, r.2.1 = .receive k₂ → ∀ x, (k₂ x).Closed)
    (P : ProbOracleComp (fun _ : Fin ops × Word => Word) Word) :
    ∃ ρ : PMF (Word × (List Word → (Word → Prop) → PMF Word)),
      (ProbOracleComp.runWith handler P (⟨.receive k₁, {}⟩ : GameState α)).bind finState =
        ρ.bind fun wν => twoRoundEnd k₁ wν.1 wν.2 := by
  classical
  choose μ hμ using fun P : ProbOracleComp (fun _ : Fin ops × Word => Word) Word =>
    mixture_of_pending' (α := α) P
  induction P using ProbOracleComp.induction with
  | pure a =>
    refine ⟨PMF.pure (a, fun _ _ => PMF.pure []), ?_⟩
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, finState, twoRoundEnd]
    rw [drain_eq_advance_bind]
    refine congrArg _ (funext fun r => ?_)
    rcases r with ⟨sent, cont, ctx⟩
    cases cont <;> simp [finState]
  | sample_bind n cont ih =>
    choose ρ hρ using ih
    refine ⟨(ProbComp.eval (ProbComp.unifFin n)).bind ρ, ?_⟩
    rw [ProbOracleComp.runWith_sample_bind, PMF.bind_bind, PMF.bind_bind]
    exact congrArg _ (funext hρ)
  | query_bind q cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind]
    by_cases h0 : q.1.val = 0
    · by_cases hig : k₁ q.2 = .ignore
      · obtain ⟨ρ, hρ⟩ := ih []
        refine ⟨ρ, ?_⟩
        rw [handler_receive_ignore h0 hig, PMF.pure_bind]
        exact hρ
      refine ⟨PMF.pure (q.2, fun sent => μ (cont (Prog.instanceWord sent))), ?_⟩
      rw [handler_receive h0 hig]
      simp only [PMF.bind_map, PMF.pure_bind, twoRoundEnd]
      refine PMF.bind_congr_support _ fun r hr => ?_
      obtain ⟨hor, hcl⟩ := hk₁ q.2 r hr
      rcases r with ⟨sent, rest, ctx⟩
      simp only [Function.comp]
      by_cases hrecv : ∃ k₂, rest = .receive k₂
      · obtain ⟨k₂, rfl⟩ := hrecv
        exact hμ _ k₂ (hcl k₂ rfl) ctx hor
      · have hs : (⟨rest, ctx⟩ : GameState α).Inert :=
          ⟨fun k h => hrecv ⟨k, h⟩, hor⟩
        rw [PMF.bind_congr_support _ (g := fun _ => PMF.pure (rest, ctx)), PMF.bind_const]
        · cases rest <;> first | rfl | exact absurd ⟨_, rfl⟩ hrecv
        · intro x hx
          have hx2 := runWith_inert hs _ x hx
          rcases x with ⟨o, s⟩
          simp only at hx2
          subst hx2
          exact finState_inert hs o
    · obtain ⟨ρ, hρ⟩ := ih []
      refine ⟨ρ, ?_⟩
      have : handler (α := α) q (⟨.receive k₁, {}⟩ : GameState α) =
          PMF.pure ([], ⟨.receive k₁, {}⟩) := by
        simp only [handler, h0, ite_false]
        rfl
      rw [this, PMF.pure_bind]
      exact hρ

end Pending

/-- The `(end, context)` law of a run. -/
theorem run_final {ops : ℕ} (g : Prog Bool) (input : Word) (A : Machine ops) :
    (g.run input A).map (fun r => (r.final, r.ctx)) =
      (Prog.advance g {}).bind fun r =>
        (A.runWith handler (Prog.instanceWord (input :: r.1)) (⟨r.2.1, r.2.2⟩ : GameState Bool)).bind
          finState := by
  unfold Prog.run
  rw [PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [PMF.map_bind]
  refine congrArg _ (funext fun o => ?_)
  rcases o with ⟨out, ⟨cont, ctx⟩⟩
  cases cont <;> simp [finState, PMF.map_comp, Function.comp_def, PMF.pure_map]
  exact PMF.map_id _

/-- **Inputs chosen by the adversary.** If a script receives a value and then runs a closed
script, a statistical winning bound follows from the bound for each value at which no `require`
fails. -/
theorem PrWinsLe.of_forall_inputs {β : Type} [Encoding β] {ops : ℕ} {k : β → Prog Bool}
    (hk : ∀ b, (k b).Closed) {input : Word} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ b, (∀ e ∈ (Prog.drain (k b) [] {}).support, e.2.violated = false) →
      prob (Prog.drain (k b) [] {}) (fun e => Result.wins ⟨[], e.1, e.2⟩) ≤ ε) :
    PrWinsLe ops (Prog.recv k) input ε := by
  intro A hA
  -- The rest of the script after the message `w`.
  let k' : Word → Prog Bool := fun w => match decode w with
    | some b => k b
    | none => .ignore
  have hk' : ∀ w, (k' w).Closed := by
    intro w; simp only [k']; split
    · exact hk _
    · trivial
  have hrecv : Prog.recv k = .receive k' := rfl
  obtain ⟨μ, hμ⟩ := mixture_of_pending (ops := ops) hk'
    (A.machine.runOracle A.time (Prog.instanceWord [input]))
  have hfin : (( Prog.recv k).run input A).map (fun r => (r.final, r.ctx)) =
      μ.bind fun w => Prog.drain (k' w) [] {} := by
    rw [run_final, hrecv]
    simp only [Prog.advance, PMF.pure_bind]
    exact hμ
  -- Winning and violation depend only on the end and the context.
  have hwin : Prog.winProb (Prog.recv k) input A =
      prob (μ.bind fun w => Prog.drain (k' w) [] {}) (fun e => Result.wins ⟨[], e.1, e.2⟩) := by
    rw [← hfin]
    unfold Prog.winProb prob
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [hwin]
  unfold prob
  apply ENNReal.toReal_le_of_le_ofReal hε
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' w, μ w * (Prog.drain (k' w) [] {}).toOuterMeasure
          {e | Result.wins ⟨[], e.1, e.2⟩ = true}
      ≤ ∑' w, μ w * ENNReal.ofReal ε := by
        refine tsum_le_tsum fun w => ?_
        by_cases hw : w ∈ μ.support
        · gcongr
          simp only [k']
          split
          · rename_i b hb
            -- The adversary is admissible, so no `require` fails at `b`.
            have hadm : ∀ e ∈ (Prog.drain (k b) [] {}).support, e.2.violated = false := by
              intro e he
              have hmem : e ∈ ((Prog.recv k).run input A |>.map
                  fun r => (r.final, r.ctx)).support := by
                rw [hfin, PMF.mem_support_bind_iff]
                exact ⟨w, hw, by simp only [k', hb]; exact he⟩
              rw [PMF.mem_support_map_iff] at hmem
              obtain ⟨r, hr, rfl⟩ := hmem
              exact hA r hr
            have := h b hadm
            unfold prob at this
            have hfin' : (Prog.drain (k b) [] {}).toOuterMeasure
                {e | Result.wins ⟨[], e.1, e.2⟩ = true} ≠ ⊤ :=
              ne_top_of_le_ne_top ENNReal.one_ne_top
                (((Prog.drain (k b) [] {}).toOuterMeasure_mono (t := Set.univ)
                  (Set.subset_univ _)).trans (le_of_eq ((Prog.drain (k b) [] {}).toOuterMeasure_apply_eq_one_iff
                    Set.univ |>.mpr (Set.subset_univ _))))
            exact (ENNReal.le_ofReal_iff_toReal_le hfin' hε).mpr this
          · simp [Prog.drain, Result.wins]
        · simp [(PMF.apply_eq_zero_iff μ w).mpr hw]
    _ = ENNReal.ofReal ε := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **A mixture bound.** If the end of a run of an admissible adversary is a mixture of laws `F x`,
each winning with probability at most `ε` when no `require` fails in it, the adversary wins with
probability at most `ε`. -/
theorem winProb_le_of_mixture {ops : ℕ} {g : Prog Bool} {input : Word} {A : Machine ops}
    (hA : g.Admissible input A) {γ : Type} (ρ : PMF γ) (F : γ → PMF (Prog Bool × Ctx))
    (hfin : (g.run input A).map (fun r => (r.final, r.ctx)) = ρ.bind F) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x, (∀ e ∈ (F x).support, e.2.violated = false) →
      prob (F x) (fun e => Result.wins ⟨[], e.1, e.2⟩) ≤ ε) :
    g.winProb input A ≤ ε := by
  have hwin : g.winProb input A = prob (ρ.bind F) (fun e => Result.wins ⟨[], e.1, e.2⟩) := by
    rw [← hfin]
    unfold Prog.winProb prob
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [hwin]
  unfold prob
  apply ENNReal.toReal_le_of_le_ofReal hε
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' x, ρ x * (F x).toOuterMeasure {e | Result.wins ⟨[], e.1, e.2⟩ = true}
      ≤ ∑' x, ρ x * ENNReal.ofReal ε := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ ρ.support
        · gcongr
          have hadm : ∀ e ∈ (F x).support, e.2.violated = false := by
            intro e he
            have hmem : e ∈ ((g.run input A).map fun r => (r.final, r.ctx)).support := by
              rw [hfin, PMF.mem_support_bind_iff]
              exact ⟨x, hx, he⟩
            rw [PMF.mem_support_map_iff] at hmem
            obtain ⟨r, hr, rfl⟩ := hmem
            exact hA r hr
          have := h x hadm
          unfold prob at this
          have hfin' : (F x).toOuterMeasure {e | Result.wins ⟨[], e.1, e.2⟩ = true} ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.one_ne_top
              (((F x).toOuterMeasure_mono (t := Set.univ) (Set.subset_univ _)).trans
                (le_of_eq (((F x).toOuterMeasure_apply_eq_one_iff Set.univ).mpr
                  (Set.subset_univ _))))
          exact (ENNReal.le_ofReal_iff_toReal_le hfin' hε).mpr this
        · simp [(PMF.apply_eq_zero_iff ρ x).mpr hx]
    _ = ENNReal.ofReal ε := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Correctness and unpredictability over two rounds.** For a script `receive k₁` whose rest,
after each first message, declares no oracle and waits at most once more for a closed rest, a
bound for every first message `w` and every law `ν` of the second message given the words sent in
between gives the bound against every admissible adversary. -/
theorem PrWinsLe.of_two_rounds {ops : ℕ} {k₁ : Word → Prog Bool}
    (hk₁ : ∀ w, ∀ r ∈ (Prog.advance (k₁ w) {}).support, r.2.2.oracles = [] ∧
      ∀ k₂, r.2.1 = .receive k₂ → ∀ x, (k₂ x).Closed)
    {input : Word} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ w ν, (∀ e ∈ (twoRoundEnd k₁ w ν).support, e.2.violated = false) →
      prob (twoRoundEnd k₁ w ν) (fun e => Result.wins ⟨[], e.1, e.2⟩) ≤ ε) :
    PrWinsLe ops (.receive k₁) input ε := by
  intro A hA
  obtain ⟨ρ, hρ⟩ := mixture_of_two_rounds (ops := ops) hk₁
    (A.machine.runOracle A.time (Prog.instanceWord [input]))
  refine winProb_le_of_mixture hA ρ (fun x => twoRoundEnd k₁ x.1 x.2) ?_ hε fun x => h x.1 x.2
  rw [run_final]
  simp only [Prog.advance, PMF.pure_bind]
  exact hρ

/-! ### Unfolding scripts -/

namespace Prog

variable {α β : Type}

@[simp] theorem advance_draw {_ : Encoding β} (D : PMF β) (k : β → Prog α) (c : Ctx) :
    advance (Prog.draw D k) c = D.bind fun b => advance (k b) c := by
  simp only [Prog.draw, advance, PMF.bind_map]
  congr 1
  funext b
  simp

@[simp] theorem advance_drawable {_ : Encoding β} (D : PMF β) (k : β → Prog α) (c : Ctx) :
    advance (Drawable.prog D k) c = D.bind fun b => advance (k b) c :=
  advance_draw D k c

@[simp] theorem advance_give {_ : Encoding β} (b : β) (k : Prog α) (c : Ctx) :
    advance (Prog.give b k) c = (advance k c).map fun r => (encode b :: r.1, r.2) := rfl

@[simp] theorem advance_done (a : α) (c : Ctx) :
    advance (.done a : Prog α) c = PMF.pure ([], .done a, c) := rfl

@[simp] theorem advance_receive (k : Word → Prog α) (c : Ctx) :
    advance (.receive k) c = PMF.pure ([], .receive k, c) := rfl

@[simp] theorem advance_recv {_ : Encoding β} (k : β → Prog α) (c : Ctx) :
    advance (Prog.recv k) c = PMF.pure ([], Prog.recv k, c) := rfl

@[simp] theorem advance_drawable_call {_ : Outs β} (call : AlgCall β) (k : β → Prog α)
    (c : Ctx) : advance (Drawable.prog call k) c = call.law.bind fun o =>
      advance (match Outs.decodeOuts o with | some b => k b | none => .fault) c := by
  simp only [Drawable.prog, advance, PMF.bind_map]
  congr 1
  funext o
  simp [Function.comp_def] <;> rfl

open Classical in
@[simp] theorem advance_require (P : Prop) (k : Prog α) (c : Ctx) :
    advance (.require P k) c = if P then advance k c else PMF.pure ([], .lose, c.violate) := rfl

@[simp] theorem drain_draw {_ : Encoding β} (D : PMF β) (k : β → Prog α) (o : Word) (c : Ctx) :
    drain (Prog.draw D k) o c = D.bind fun b => drain (k b) o c := by
  simp only [Prog.draw, drain, PMF.bind_map]
  congr 1
  funext b
  simp

@[simp] theorem drain_drawable {_ : Encoding β} (D : PMF β) (k : β → Prog α) (o : Word)
    (c : Ctx) : drain (Drawable.prog D k) o c = D.bind fun b => drain (k b) o c :=
  drain_draw D k o c

@[simp] theorem drain_drawable_call {_ : Outs β} (call : AlgCall β) (k : β → Prog α) (o : Word)
    (c : Ctx) : drain (Drawable.prog call k) o c = call.law.bind fun r =>
      drain (match Outs.decodeOuts r with | some b => k b | none => .fault) o c := by
  simp only [Drawable.prog, drain, PMF.bind_map]
  congr 1
  funext r
  simp [Function.comp_def] <;> rfl

@[simp] theorem drain_give {_ : Encoding β} (b : β) (k : Prog α) (o : Word) (c : Ctx) :
    drain (Prog.give b k) o c = drain k o c := rfl

@[simp] theorem drain_done (a : α) (o : Word) (c : Ctx) :
    drain (.done a : Prog α) o c = PMF.pure (.done a, c) := rfl

@[simp] theorem drain_ignore (o : Word) (c : Ctx) :
    drain (.ignore : Prog α) o c = PMF.pure (.lose, c) := rfl

@[simp] theorem advance_ignore (c : Ctx) :
    advance (.ignore : Prog α) c = PMF.pure ([], .lose, c) := rfl

@[simp] theorem drain_lose (o : Word) (c : Ctx) :
    drain (.lose : Prog α) o c = PMF.pure (.lose, c) := rfl

open Classical in
@[simp] theorem drain_require (P : Prop) (k : Prog α) (o : Word) (c : Ctx) :
    drain (.require P k) o c = if P then drain k o c else PMF.pure (.lose, c.violate) := rfl

open Classical in
@[simp] theorem drain_winsIf (P : Prop) (o : Word) (c : Ctx) :
    drain (Prog.winsIf P) o c = PMF.pure (.done (decide P), c) := rfl

@[simp] theorem instanceWord_singleton (w : Word) : instanceWord [w] = w := rfl

@[simp] theorem decodeOuts_single {_ : Encoding β} (w : Word) :
    (Outs.decodeOuts [w] : Option β) = decode w := rfl

@[simp] theorem decode_word (w : Word) : (decode w : Option Word) = some w :=
  Encoding.decode_eq_some.mpr rfl

/-! #### Closed scripts -/

theorem closed_draw {_ : Encoding β} (D : PMF β) {k : β → Prog α} (hk : ∀ b, (k b).Closed) :
    (Prog.draw D k).Closed := by
  intro w
  show (match decode w with | some b => k b | none => .fault).Closed
  split
  · exact hk _
  · trivial

theorem closed_drawable {_ : Encoding β} (D : PMF β) {k : β → Prog α}
    (hk : ∀ b, (k b).Closed) : (Drawable.prog D k).Closed := closed_draw D hk

theorem closed_drawable_call {_ : Outs β} (call : AlgCall β) {k : β → Prog α}
    (hk : ∀ b, (k b).Closed) : (Drawable.prog call k).Closed := by
  intro w
  show (match (decode w : Option (List Word)).bind Outs.decodeOuts with
    | some b => k b | none => .fault).Closed
  split
  · exact hk _
  · trivial

theorem closed_give {_ : Encoding β} (b : β) {k : Prog α} (hk : k.Closed) :
    (Prog.give b k).Closed := hk

theorem closed_require (P : Prop) {k : Prog α} (hk : k.Closed) : (Prog.require P k).Closed := hk

theorem closed_done (a : α) : (Prog.done a).Closed := trivial

theorem closed_winsIf (P : Prop) : (Prog.winsIf P).Closed := trivial

@[simp] theorem encode_word (w : Word) : encode w = w := rfl

end Prog

/-! ### Two scripts that agree after a `receive`

`Prog.run_receive_congr`: two scripts waiting at `receive k` and `receive k'` give the same law of
results against every adversary when `k w` and `k' w` run alike for every message `w` (the same
`advance` and the same `drain`). With `Prog.noFault_of_closed`, this gives an advantage `0`
(`advantage_eq_zero`). -/

section Congr

variable {α : Type} {ops : ℕ}

/-- An oracle answers from the context only; the script in the state is carried along. -/
theorem answerOracle_cont (i : ℕ) (q : Word) (s : GameState α) :
    answerOracle i q s = (answerOracle i q (⟨.lose, s.ctx⟩ : GameState α)).map
      fun r => (r.1, ⟨s.cont, r.2.ctx⟩) := by
  rcases s with ⟨cont, c⟩
  unfold answerOracle
  dsimp only
  split
  · simp [PMF.pure_map]
  · split
    · simp [PMF.pure_map]
    · split
      · simp [PMF.pure_map]
      · rw [PMF.map_comp]
        congr 1
        funext r
        rcases r with ⟨_ | a, c'⟩ <;> rfl

/-- The end of a run, as in `Prog.run`. -/
noncomputable def finResult (o : Word × GameState α) : PMF (Result α) :=
  match o.2.cont with
  | .receive k => (Prog.drain (k o.1) [] o.2.ctx).map fun e => ⟨o.1, e.1, e.2⟩
  | p => PMF.pure ⟨o.1, p, o.2.ctx⟩

theorem run_eq (g : Prog α) (input : Word) (A : Machine ops) :
    g.run input A = (Prog.advance g {}).bind fun r =>
      (A.runWith handler (Prog.instanceWord (input :: r.1)) (⟨r.2.1, r.2.2⟩ : GameState α)).bind
        finResult := rfl

theorem runWith_receive_congr {k k' : Word → Prog α}
    (hig : ∀ w, k w = .ignore ↔ k' w = .ignore)
    (hadv : ∀ w c, Prog.advance (k w) c = Prog.advance (k' w) c)
    (hdr : ∀ w c, Prog.drain (k w) [] c = Prog.drain (k' w) [] c)
    (P : ProbOracleComp (fun _ : Fin ops × Word => Word) Word) (c : Ctx) :
    (ProbOracleComp.runWith handler P (⟨.receive k, c⟩ : GameState α)).bind finResult =
      (ProbOracleComp.runWith handler P (⟨.receive k', c⟩ : GameState α)).bind finResult := by
  induction P using ProbOracleComp.induction generalizing c with
  | pure a => simp [finResult, hdr]
  | sample_bind n cont ih =>
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.bind_bind,
      PMF.bind_bind]
    exact congrArg _ (funext fun i => ih i c)
  | query_bind q cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, PMF.bind_bind, PMF.bind_bind]
    by_cases h0 : q.1.val = 0
    · by_cases hi : k q.2 = .ignore
      · rw [handler_receive_ignore h0 hi, handler_receive_ignore h0 ((hig _).mp hi), PMF.pure_bind,
          PMF.pure_bind]
        exact ih _ c
      · rw [handler_receive h0 hi, handler_receive h0 (fun h => hi ((hig _).mpr h)), hadv]
    · simp only [handler, h0, ite_false]
      rw [answerOracle_cont, answerOracle_cont (s := ⟨.receive k', c⟩)]
      simp only [PMF.bind_map, Function.comp_def]
      exact congrArg _ (funext fun r => ih r.1 r.2.ctx)

/-- **Two scripts that agree after a `receive`** have the same law of results. -/
theorem run_receive_congr {k k' : Word → Prog α}
    (hig : ∀ w, k w = .ignore ↔ k' w = .ignore)
    (hadv : ∀ w c, Prog.advance (k w) c = Prog.advance (k' w) c)
    (hdr : ∀ w c, Prog.drain (k w) [] c = Prog.drain (k' w) [] c)
    (input : Word) (A : Machine ops) :
    (Prog.receive k).run input A = (Prog.receive k').run input A := by
  rw [run_eq, run_eq]
  simp only [Prog.advance, PMF.pure_bind]
  exact runWith_receive_congr hig hadv hdr _ {}

/-- The results of a script waiting at `receive k`, with `k w` closed, have the ends of the
`k w`. -/
theorem run_receive_final {k : Word → Prog α} (hk : ∀ w, (k w).Closed) (input : Word)
    (A : Machine ops) : ∀ r ∈ ((Prog.receive k).run input A).support,
      ∃ w, (r.final, r.ctx) ∈ (Prog.drain (k w) [] {}).support := by
  intro r hr
  obtain ⟨μ, hμ⟩ := mixture_of_pending (ops := ops) hk
    (A.machine.runOracle A.time (Prog.instanceWord [input]))
  have hfin : ((Prog.receive k).run input A).map (fun r => (r.final, r.ctx)) =
      μ.bind fun w => Prog.drain (k w) [] {} := by
    rw [← hμ]
    unfold Prog.run
    simp only [Prog.advance, PMF.pure_bind, PMF.map_bind]
    refine congrArg _ (funext fun o => ?_)
    rcases o with ⟨out, ⟨cont, ctx⟩⟩
    cases cont <;> simp [finState, PMF.map_comp, Function.comp_def, PMF.pure_map]
    exact PMF.map_id _
  have hmem : (r.final, r.ctx) ∈ (((Prog.receive k).run input A).map
      fun r => (r.final, r.ctx)).support := (PMF.mem_support_map_iff _ _ _).mpr ⟨r, hr, rfl⟩
  rw [hfin, PMF.mem_support_bind_iff] at hmem
  obtain ⟨w, -, hw⟩ := hmem
  exact ⟨w, hw⟩

theorem recvK_closed {_ : Encoding β} {k : β → Prog α} (hk : ∀ b, (k b).Closed) (w : Word) :
    (Prog.recvK k w).Closed := by
  unfold Prog.recvK
  split
  · exact hk _
  · trivial

/-- **Two scripts that agree after receiving a value** have the same law of results. -/
theorem run_recv_congr {β : Type} {_ : Encoding β} {k k' : β → Prog α}
    (hig : ∀ b, k b = .ignore ↔ k' b = .ignore)
    (hadv : ∀ b c, Prog.advance (k b) c = Prog.advance (k' b) c)
    (hdr : ∀ b c, Prog.drain (k b) [] c = Prog.drain (k' b) [] c)
    (input : Word) (A : Machine ops) :
    (Prog.recv k).run input A = (Prog.recv k').run input A := by
  refine run_receive_congr (fun w => ?_) (fun w c => ?_) (fun w c => ?_) input A
  · unfold Prog.recvK
    split
    · exact hig _
    · exact Iff.rfl
  · unfold Prog.recvK
    split
    · exact hadv _ c
    · rfl
  · unfold Prog.recvK
    split
    · exact hdr _ c
    · rfl

/-- The results of a script that receives a value and then runs a closed script: a loss on a
message that encodes no value, or an end of the rest at some value. -/
theorem run_recv_final {β : Type} {_ : Encoding β} {k : β → Prog α} (hk : ∀ b, (k b).Closed)
    (input : Word) (A : Machine ops) : ∀ r ∈ ((Prog.recv k).run input A).support,
      (r.final, r.ctx) = (.lose, {}) ∨ ∃ b, (r.final, r.ctx) ∈ (Prog.drain (k b) [] {}).support := by
  intro r hr
  obtain ⟨w, hw⟩ := run_receive_final (recvK_closed hk) input A r hr
  unfold Prog.recvK at hw
  split at hw
  · exact Or.inr ⟨_, hw⟩
  · left
    simpa [Prog.drain] using hw

/-- Two worlds with the same law of results, none of which has a fault, give advantage `0`. -/
theorem advantage_eq_zero {g : Bool → Prog Unit} {input : Word} {A : Machine ops}
    (hrun : (g true).run input A = (g false).run input A)
    (hnf : ∀ r ∈ ((g true).run input A).support, r.ctx.faulted = false ∧ r.final ≠ .fault) :
    advantage g input A = 0 := by
  unfold advantage Prog.guessProb prob
  rw [← hrun, sub_eq_zero]
  congr 1
  rw [← PMF.toOuterMeasure_apply_inter_support, ← PMF.toOuterMeasure_apply_inter_support
    (s := {b | Result.guess false b = true})]
  congr 1
  ext r
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, PMF.mem_support_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩ <;>
  · obtain ⟨hf, hfin⟩ := hnf r h2
    unfold Result.guess at h1 ⊢
    rw [hf] at h1 ⊢
    revert h1 hfin
    cases r.final <;> simp

/-- Advantage `0` for every adversary gives indistinguishability at every growth. -/
theorem IndistAt.of_advantage_eq_zero {g : ℕ → Bool → Prog Unit} {input : ℕ → Word} (t : Growth)
    (h : ∀ n (A : Machine ops), GuessAdmissible (g n) (input n) A →
      advantage (g n) (input n) A = 0) :
    IndistAt ops g input t := by
  intro ε _
  refine Filter.Eventually.of_forall fun n A => ?_
  show t.bound (-ε) n * guessGain (g n) (input n) A ≤ _
  have : guessGain (g n) (input n) A = 0 := by
    unfold guessGain
    split
    · rw [h n A ‹_›]; ring
    · rfl
  rw [this, mul_zero]
  exact Nat.cast_nonneg _

/-- A bound `0` on the advantage at every index gives indistinguishability at every growth. -/
theorem IndistAt.of_prGuessLe_zero {g : ℕ → Bool → Prog Unit} {input : ℕ → Word} (t : Growth)
    (h : ∀ n, PrGuessLe ops (g n) (input n) 0) : IndistAt ops g input t :=
  IndistAt.of_advantage_eq_zero t fun n A hA => abs_nonpos_iff.mp (h n A hA)

end Congr

end SigabaNeo.DSL
