import SigabaNeoStd.Foundations.MerklePuzzle.BridgeAdmissible

/-! # The game `Lazy` as oracle programs

`lazy_real`, `lazy_ideal`, `checked_bridge` and `checked_eq`, used by `ro_bridge` in
`SigabaNeoStd.Foundations.MerklePuzzle.Interface`.

* `Lazy` declares its oracle and ends at once (`advance_lazyGame`); `toStrategy p` then runs `p`
  against the game's handler (`runStrategy_lazy`), each `Hash` query answered by the body of `H`.
* Real game: the state of the game, read as (fault flag, history) (`realRep`), follows the
  checked routing (`real_step`, `ProbOracleComp.runWith_map_state_of_invariant`).
* Ideal game: the log of `H`, read as a history (`idealRep`), follows `lazyImpl`; the invariant
  is that the table `T` is the table of the log (`IdealInv`).
* `checked_bridge`: `Random` (`random_of_holds`, with `lazy_admissible`) and the two games.
* `checked_eq`: `checked_bridge` for `p` and `!p` forces the probability of an invalid answer to `0`;
  the checked and the flagged unchecked runs agree until that event (`untilBad_apply`).
-/

namespace SigabaNeo.MerklePuzzle.Interface

open Cslib SigabaNeo SigabaNeo.DSL SigabaNeo.Foundations

/-! ### Generic lemmas -/

theorem prob_map {β γ : Type} (μ : PMF β) (f : β → γ) (E : γ → Bool) :
    prob (μ.map f) E = prob μ (E ∘ f) := by
  unfold prob
  rw [PMF.toOuterMeasure_map_apply]
  rfl

/-! ### The game `Lazy` -/

/-- The oracle body of `Lazy`. -/
noncomputable def lazyBody (ℓ : ℕ → ℕ) (κ : ℕ) (isReal : Bool) : Bits → Body :=
  Body.args fun (x : Bits) =>
    Body.readVar 0 fun (_ : Bits ⇀ BitVec (ℓ κ)) =>
      if isReal = true then
        Answerable.answer (Call.oracle 0 (bits x) : Call (BitVec (ℓ κ)))
      else
        Body.readVar 0 fun (T : Bits ⇀ BitVec (ℓ κ)) =>
          match T.get x with
          | some h => Answerable.answer h
          | none =>
            Drawable.body (uniform (BitVec (ℓ κ))) fun h =>
              Body.readVar 0 fun (T : Bits ⇀ BitVec (ℓ κ)) =>
                Body.assign 0 (T.set x h) (Answerable.answer h)

theorem lazyGame_eq (ℓ : ℕ → ℕ) (κ : ℕ) (b : Bool) :
    lazyGame ℓ κ b = Prog.var (∅ : Bits ⇀ BitVec (ℓ κ))
      (Prog.readVar 0 fun (_ : Bits ⇀ BitVec (ℓ κ)) =>
        Prog.oracle false (lazyBody ℓ κ b) (Prog.done ())) := rfl

/-- The context once `Lazy` has declared its oracle. -/
noncomputable def ctx0 (ℓ : ℕ → ℕ) (κ : ℕ) (b : Bool) (E : Ext) : Ctx :=
  { ext := E, vars := [bits (∅ : Bits ⇀ BitVec (ℓ κ))],
    oracles := [⟨false, lazyBody ℓ κ b, true, []⟩] }

theorem advance_lazyGame (ℓ : ℕ → ℕ) (κ : ℕ) (b : Bool) (E : Ext) :
    (lazyGame ℓ κ b).advance { ext := E } = PMF.pure ([], .done (), ctx0 ℓ κ b E) := by
  rw [lazyGame_eq]
  simp [Prog.var, Prog.readVar, Prog.advance, Ctx.varOf, ctx0]

/-- The adversary's handler on channel `1` (`H`) and the rest, as `toLazyRoute` uses it. -/
noncomputable abbrev lazyHandler (q : Fin O.ops × Bits) : StateT (GameState Unit) PMF Bits :=
  ProbOracleComp.runWith (handler (α := Unit) (ops := 1 + 0 + 1)) (toLazyRoute q)

theorem runWith_toStrategy (p : OProg Bool) (w : Bits) (s : GameState Unit) :
    ProbOracleComp.runWith (handler (α := Unit) (ops := 1 + 0 + 1)) (toStrategy p w) s =
      (ProbOracleComp.runWith lazyHandler p s).map
        fun x => (if x.1 then [true] else [false], x.2) := by
  unfold toStrategy
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_interpret_sumHandler]
  simp only [ProbOracleComp.runWith_pure]
  rfl

theorem lazyHandler_eq (q : Fin O.ops × Bits) (s : GameState Unit) (hE : s.ctx.ext.advOps = 0) :
    lazyHandler q s = if q.1.val = 0 then answerOracle 0 q.2 s else PMF.pure ([], s) := by
  unfold lazyHandler toLazyRoute
  split_ifs with h
  · rw [ProbOracleComp.runWith_query, handler_of_ne_zero (by simp) hE]
    rfl
  · rw [ProbOracleComp.runWith_pure]

theorem eval_lazyBody_true (ℓ : ℕ → ℕ) (κ : ℕ) (x : Bits) (c : Ctx)
    (hv : c.vars = [bits (∅ : Bits ⇀ BitVec (ℓ κ))]) :
    (lazyBody ℓ κ true x).eval c = (c.ext.query true 0 x c.extLog).map fun r =>
      match (fromBits r.1 : Option (BitVec (ℓ κ))) with
      | some b => (some (bits b), { c with extLog := r.2 })
      | none => (some [], { c with extLog := r.2, faulted := true }) := by
  rcases c with ⟨o, v, f, a, vars, e, lg⟩
  simp only at hv
  subst hv
  simp [lazyBody, Body.args, Body.readVar, Body.eval, Ctx.varOf, Answerable.answer,
    Drawable.body, Call.oracle, Call.step, Ctx.step]
  rw [PMF.map]
  congr 1
  funext r
  simp only [Function.comp]
  cases h : (fromBits r.1 : Option (BitVec (ℓ κ))) <;> simp [h, Body.reply, Body.eval]

theorem eval_lazyBody_false (ℓ : ℕ → ℕ) (κ : ℕ) (x : Bits) (c : Ctx) (T : Bits ⇀ BitVec (ℓ κ))
    (hv : c.vars = [bits T]) :
    (lazyBody ℓ κ false x).eval c = match T.get x with
      | some h => PMF.pure (some (bits h), c)
      | none => (uniform (BitVec (ℓ κ))).map fun h => (some (bits h), c.setVarOf 0 (bits (T.set x h))) := by
  simp [lazyBody, Body.args, Body.readVar, Body.eval, Ctx.varOf, hv, Answerable.answer,
    Drawable.body, Body.draw]
  cases T.get x with
  | some h => simp [Body.reply, Body.eval]
  | none =>
    simp [Body.eval, Body.assign, Ctx.varOf, Ctx.setVarOf, hv, Body.reply,
      Function.comp_def, PMF.map]

theorem answerOracle_single (b : Bits → Body) (lg : List (Bits × Bits)) (x : Bits)
    (s : GameState Unit) (ho : s.ctx.oracles = [⟨false, b, true, lg⟩]) :
    answerOracle 0 x s = ((b x).eval s.ctx).map fun r =>
      match r.1 with
      | none => ([], { s with ctx := r.2 })
      | some a => (a, { s with ctx := r.2.record 0 (x, a) }) := by
  unfold answerOracle
  rw [ho]
  rfl

/-! ### The ideal game -/

/-- What stays true while the ideal `Lazy` runs: the table `T` of `H` is the table of its log. -/
def IdealInv (ℓ : ℕ → ℕ) (κ : ℕ) (s : GameState Unit) : Prop :=
  s.cont = .done () ∧ s.ctx.ext.advOps = 0 ∧ s.ctx.faulted = false ∧
  ∃ (T : Bits ⇀ BitVec (ℓ κ)) (lg : List (Bits × Bits)), s.ctx.vars = [bits T] ∧
    s.ctx.oracles = [⟨false, lazyBody ℓ κ false, true, lg⟩] ∧
    ∀ y, (T.get y).map bits = lg.lookup y

theorem lazyHandler_ideal (ℓ : ℕ → ℕ) (κ : ℕ) (q : Fin O.ops × Bits) (s : GameState Unit)
    (hE : s.ctx.ext.advOps = 0) (T : Bits ⇀ BitVec (ℓ κ)) (lg : List (Bits × Bits))
    (hv : s.ctx.vars = [bits T]) (ho : s.ctx.oracles = [⟨false, lazyBody ℓ κ false, true, lg⟩]) :
    lazyHandler q s = if q.1.val = 0 then
      (match T.get q.2 with
      | some h => PMF.pure (bits h, ⟨s.cont, { s.ctx with
              oracles := [⟨false, lazyBody ℓ κ false, true, lg ++ [(q.2, bits h)]⟩] }⟩)
      | none => (uniform (BitVec (ℓ κ))).map fun h => (bits h, ⟨s.cont, { s.ctx with
              vars := [bits (T.set q.2 h)]
              oracles := [⟨false, lazyBody ℓ κ false, true, lg ++ [(q.2, bits h)]⟩] }⟩))
    else PMF.pure ([], s) := by
  rw [lazyHandler_eq q s hE]
  split_ifs with h0
  · rw [answerOracle_single _ lg _ s ho, eval_lazyBody_false ℓ κ q.2 s.ctx T hv]
    cases T.get q.2 with
    | some h => simp [Ctx.record, ho]
    | none =>
      simp [PMF.map_comp, Function.comp_def, Ctx.record, Ctx.setVarOf, ho, hv]
  · rfl

/-- The history a log of `H` stands for. -/
def histOf (lg : List (Bits × Bits)) : List ExtEntry := lg.map fun e => (0, e.1, e.2)

/-- The history the ideal game stands for. -/
def idealRep (s : GameState Unit) : List ExtEntry := histOf (s.ctx.logOf 0)

theorem roExt_answer_histOf (J : OracleImpl 2) (lg : List (Bits × Bits)) (q : ℕ × Bits) :
    (roExt J).answer (histOf lg) q =
      if h : q.1 < 2 then J (lg.map fun e => ((0 : Fin 2), e.1, e.2)) (⟨q.1, h⟩, q.2)
      else PMF.pure [] := by
  simp only [roExt, Ext.ofImpl, histOf]
  congr 2
  induction lg with
  | nil => rfl
  | cons e lg ih => simp

theorem roExt_answer_histOf_zero (J : OracleImpl 2) (lg : List (Bits × Bits)) (x : Bits) :
    (roExt J).answer (histOf lg) (0, x) = J (lg.map fun e => ((0 : Fin 2), e.1, e.2)) (0, x) := by
  rw [roExt_answer_histOf]
  rfl

theorem lazyImpl_histOf (ℓ : ℕ → ℕ) (κ : ℕ) (lg : List (Bits × Bits)) (x : Bits) :
    lazyImpl ℓ κ (lg.map fun e => ((0 : Fin 2), e.1, e.2)) (0, x) =
      match lg.lookup x with
      | some a => PMF.pure a
      | none => (uniform (BitVec (ℓ κ))).map bits := by
  have : (((lg.map fun e => ((0 : Fin 2), e.1, e.2)).filter fun e => e.1 = 0).map
      fun e => e.2) = lg := by
    induction lg with
    | nil => rfl
    | cons e lg ih => simp [ih]
  simp only [lazyImpl, ite_true]
  rw [this]
  rfl

theorem lookup_append {β : Type} (l₁ l₂ : List (Bits × β)) (y : Bits) :
    (l₁ ++ l₂).lookup y = (l₁.lookup y).or (l₂.lookup y) := by
  induction l₁ with
  | nil => rfl
  | cons e l ih =>
    by_cases h : y = e.1
    · subst h; simp [List.lookup]
    · have he : (y == e.1) = false := by simpa using h
      simp [List.lookup, he, ih]

theorem ideal_step (ℓ : ℕ → ℕ) (κ : ℕ) (q : Fin O.ops × Bits) (s : GameState Unit)
    (hs : IdealInv ℓ κ s) :
    (lazyHandler q s).map (fun x => (x.1, idealRep x.2)) =
      pubQuery (roExt (lazyImpl ℓ κ)) q (idealRep s) := by
  obtain ⟨-, hE, -, T, lg, hv, ho, hT⟩ := hs
  rw [lazyHandler_ideal ℓ κ q s hE T lg hv ho]
  have hr : idealRep s = histOf lg := by simp [idealRep, Ctx.logOf, ho]
  rw [hr]
  obtain ⟨⟨i, hi⟩, x⟩ := q
  by_cases h0 : i = 0
  · subst h0
    simp only [ite_true]
    have hq : pubQuery (roExt (lazyImpl ℓ κ)) ((⟨0, hi⟩ : Fin O.ops), x) (histOf lg) =
        ((roExt (lazyImpl ℓ κ)).answer (histOf lg) (0, x)).map
          fun a => (a, histOf lg ++ [(0, x, a)]) := by
      simp [pubQuery, Ext.query, roExt, Ext.ofImpl]
    rw [hq, roExt_answer_histOf_zero, lazyImpl_histOf]
    have := hT x
    cases hx : T.get x with
    | some h =>
      rw [hx] at this
      simp only [Option.map_some] at this
      rw [← this]
      simp [idealRep, Ctx.logOf, histOf]
    | none =>
      rw [hx] at this
      simp only [Option.map_none] at this
      rw [← this]
      simp [idealRep, Ctx.logOf, histOf, PMF.map_comp, Function.comp_def]
  · have h2 : O.ops = 2 := rfl
    obtain rfl : i = 1 := by omega
    simp [pubQuery, Ext.query, roExt, Ext.ofImpl, idealRep, Ctx.logOf, ho]

theorem lookup_single {β : Type} (x y : Bits) (b : β) :
    [(x, b)].lookup y = if y = x then some b else none := by
  by_cases h : y = x
  · subst h; simp [List.lookup]
  · have he : (y == x) = false := by simpa using h
    simp [List.lookup, he, h]

theorem ideal_preserve (ℓ : ℕ → ℕ) (κ : ℕ) (q : Fin O.ops × Bits) (s : GameState Unit)
    (hs : IdealInv ℓ κ s) (a : Bits) (s' : GameState Unit)
    (h : (a, s') ∈ (lazyHandler q s).support) : IdealInv ℓ κ s' := by
  obtain ⟨hc, hE, hf, T, lg, hv, ho, hT⟩ := hs
  rw [lazyHandler_ideal ℓ κ q s hE T lg hv ho] at h
  split_ifs at h with h0
  · cases hx : T.get q.2 with
    | some b =>
      simp only [hx, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      refine ⟨hc, hE, hf, T, _, hv, rfl, fun y => ?_⟩
      rw [lookup_append, ← hT y, lookup_single]
      by_cases hy : y = q.2
      · subst hy; simp [hx]
      · cases T.get y <;> simp [hy]
    | none =>
      simp only [hx, PMF.support_map, Set.mem_image, Prod.mk.injEq] at h
      obtain ⟨b, -, -, rfl⟩ := h
      refine ⟨hc, hE, hf, T.set q.2 b, _, rfl, rfl, fun y => ?_⟩
      rw [lookup_append, ← hT y, lookup_single]
      by_cases hy : y = q.2
      · subst hy; simp [hx]
      · rw [PartialMap.get_set_ne _ _ hy]
        cases T.get y <;> simp [hy]
  · simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨hc, hE, hf, T, lg, hv, ho, hT⟩

theorem prob_congr_support {β : Type} (μ : PMF β) {E E' : β → Bool}
    (h : ∀ x ∈ μ.support, E x = E' x) : prob μ E = prob μ E' := by
  unfold prob
  congr 1
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ μ.support
  · simp [Set.indicator, h x hx]
  · have : μ x = 0 := (PMF.apply_eq_zero_iff μ x).mpr hx
    simp [Set.indicator, this]

/-- The game state once `Lazy` has declared its oracle. -/
noncomputable def state0 (ℓ : ℕ → ℕ) (κ : ℕ) (b : Bool) (E : Ext) : GameState Unit :=
  ⟨.done (), ctx0 ℓ κ b E⟩

/-- `Lazy` against `toStrategy p`: a run of `p` against `lazyHandler`, ended by `finish`. -/
theorem runStrategy_lazy (ℓ : ℕ → ℕ) (κ : ℕ) (b : Bool) (E : Ext) (w : Bits) (p : OProg Bool)
    (hE : ∀ x ∈ (ProbOracleComp.runWith lazyHandler p (state0 ℓ κ b E)).support,
      x.2.cont = .done ()) :
    (lazyGame ℓ κ b).runStrategy w (toStrategy p) E =
      (ProbOracleComp.runWith lazyHandler p (state0 ℓ κ b E)).map fun x =>
        (⟨if x.1 then [true] else [false], .done (), x.2.ctx⟩ : Result Unit) := by
  unfold Prog.runStrategy
  rw [advance_lazyGame, PMF.pure_bind]
  change (ProbOracleComp.runWith _ (toStrategy p _) (state0 ℓ κ b E)).bind finish = _
  rw [runWith_toStrategy, PMF.bind_map, ← PMF.bind_pure_comp]
  refine PMF.bind_congr_support _ fun x hx => ?_
  rcases x with ⟨a, ⟨cont, ctx⟩⟩
  have hc : cont = .done () := hE _ hx
  subst hc
  rfl

/-- **The ideal `Lazy` runs the program against `lazyImpl`**: the table `T` of `H` is the table of
the history (an invariant for `Cslib.ProbOracleComp.runWith_simulation`), and nothing faults. -/
theorem lazy_ideal (ℓ : ℕ → ℕ) (κ : ℕ) (J : OracleImpl 2) (w : Bits) (p : OProg Bool) :
    prob ((lazyGame ℓ κ false).runStrategy w (toStrategy p) (Ext.ofImpl 2 ![true, false] J))
        (Result.guess false) =
      progProb (roExt (lazyImpl ℓ κ)) p := by
  have hs0 : IdealInv ℓ κ (state0 ℓ κ false (Ext.ofImpl 2 ![true, false] J)) :=
    ⟨rfl, rfl, rfl, ∅, [], rfl, rfl, fun _ => rfl⟩
  have hsupp : ∀ x ∈ (ProbOracleComp.runWith lazyHandler p
      (state0 ℓ κ false (Ext.ofImpl 2 ![true, false] J))).support, IdealInv ℓ κ x.2 :=
    fun x hx => ProbOracleComp.runWith_invariant lazyHandler (IdealInv ℓ κ) (ideal_preserve ℓ κ)
      p _ hs0 x.1 x.2 hx
  rw [runStrategy_lazy ℓ κ false _ w p fun x hx => (hsupp x hx).1, prob_map]
  rw [prob_congr_support _ (E' := fun x => x.1) fun x hx => ?_]
  · have key := ProbOracleComp.runWith_map_state_of_invariant lazyHandler
      (pubQuery (roExt (lazyImpl ℓ κ))) idealRep (IdealInv ℓ κ) (ideal_preserve ℓ κ)
      (fun q s hs => ideal_step ℓ κ q s hs) p _ hs0
    have h0 : idealRep (state0 ℓ κ false (Ext.ofImpl 2 ![true, false] J)) = [] := rfl
    rw [h0] at key
    unfold progProb
    rw [← key, PMF.map_comp, prob_map]
    rfl
  · obtain ⟨-, -, hf, -⟩ := hsupp x hx
    cases h : x.1 <;> simp [Result.guess, hf, h]

/-! ### The real game -/

theorem fromBits_bitVec (k : ℕ) (a : Bits) :
    (fromBits a : Option (BitVec k)).map bits = if a.length = k then some a else none := by
  cases h : (fromBits a : Option (BitVec k)) with
  | some b =>
    have hb : bits b = a := HasBits.fromBits_eq_some.mp h
    have hl : a.length = k := by
      rw [← hb]
      change (List.ofFn fun i : Fin k => b.getLsbD i).length = k
      simp
    simp [hb, hl]
  | none =>
    split_ifs with hl
    · exfalso
      subst hl
      have : bits (BitVec.ofBoolListLE a) = a := by
        change (List.ofFn fun i : Fin a.length => (BitVec.ofBoolListLE a).getLsbD i) = a
        apply List.ext_getElem (by simp)
        intro i h₁ h₂
        simp only [List.getElem_ofFn, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h₂, Option.getD_some]
      have h' := HasBits.fromBits_eq_some.mpr this
      rw [h] at h'
      cases h'
    · rfl

/-- What stays true while the real `Lazy` runs. -/
def RealInv (ℓ : ℕ → ℕ) (κ : ℕ) (J : OracleImpl 2) (s : GameState Unit) : Prop :=
  s.cont = .done () ∧ s.ctx.ext = Ext.ofImpl 2 ![true, false] J ∧
  s.ctx.vars = [bits (∅ : Bits ⇀ BitVec (ℓ κ))] ∧
  ∃ lg : List (Bits × Bits), s.ctx.oracles = [⟨false, lazyBody ℓ κ true, true, lg⟩]

theorem ext_query_zero (J : OracleImpl 2) (v : Fin 2 → Bool) (adv : ℕ) (pr : Bool) (x : Bits)
    (log : List ExtEntry) (hpr : pr = true ∨ v 0 = true) :
    (Ext.ofImpl 2 v J adv).query pr 0 x log =
      ((Ext.ofImpl 2 v J adv).answer log (0, x)).map fun b => (b, log ++ [(0, x, b)]) := by
  unfold Ext.query
  rw [ite_eq_left]
  refine ⟨Nat.zero_lt_two, ?_⟩
  rcases hpr with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa [Ext.ofImpl] using h)

theorem lazyHandler_real (ℓ : ℕ → ℕ) (κ : ℕ) (J : OracleImpl 2) (q : Fin O.ops × Bits)
    (s : GameState Unit) (hE : s.ctx.ext = Ext.ofImpl 2 ![true, false] J)
    (hv : s.ctx.vars = [bits (∅ : Bits ⇀ BitVec (ℓ κ))]) (lg : List (Bits × Bits))
    (ho : s.ctx.oracles = [⟨false, lazyBody ℓ κ true, true, lg⟩]) :
    lazyHandler q s = if q.1.val = 0 then
      ((Ext.ofImpl 2 ![true, false] J).answer s.ctx.extLog (0, q.2)).map fun a =>
        match (fromBits a : Option (BitVec (ℓ κ))) with
        | some b => (bits b, ⟨s.cont, { s.ctx with
            extLog := s.ctx.extLog ++ [(0, q.2, a)]
            oracles := [⟨false, lazyBody ℓ κ true, true, lg ++ [(q.2, bits b)]⟩] }⟩)
        | none => ([], ⟨s.cont, { s.ctx with
            extLog := s.ctx.extLog ++ [(0, q.2, a)]
            faulted := true
            oracles := [⟨false, lazyBody ℓ κ true, true, lg ++ [(q.2, [])]⟩] }⟩)
    else PMF.pure ([], s) := by
  rw [lazyHandler_eq q s (by rw [hE]; rfl)]
  split_ifs with h0
  · rw [answerOracle_single _ lg _ s ho, eval_lazyBody_true ℓ κ q.2 s.ctx hv, PMF.map_comp, hE]
    rw [ext_query_zero _ _ _ _ _ _ (Or.inl rfl), PMF.map_comp]
    congr 1
    funext a
    cases h : (fromBits a : Option (BitVec (ℓ κ))) <;> simp [h, Ctx.record, ho, hv, hE]
  · rfl

/-- The state of the checked program the real game stands for: the fault flag and the history. -/
def realRep (s : GameState Unit) : Bool × List ExtEntry := (s.ctx.faulted, s.ctx.extLog)

/-- The checked program's routing followed by the oracle, on the joint state. -/
noncomputable def realOracle (ℓ : ℕ → ℕ) (κ : ℕ) (J : OracleImpl 2) (q : Fin O.ops × Bits) :
    StateT (Bool × List ExtEntry) PMF Bits := fun st =>
  (ProbOracleComp.runWith (pubQuery (roExt J)) ((checkedRoute ℓ κ q).run st.1) st.2).map
    fun ⟨⟨a, b⟩, c⟩ => (a, b, c)

theorem real_step (ℓ : ℕ → ℕ) (κ : ℕ) (J : OracleImpl 2) (q : Fin O.ops × Bits)
    (s : GameState Unit) (hs : RealInv ℓ κ J s) :
    (lazyHandler q s).map (fun x => (x.1, realRep x.2)) = realOracle ℓ κ J q (realRep s) := by
  obtain ⟨-, hE, hv, lg, ho⟩ := hs
  rw [lazyHandler_real ℓ κ J q s hE hv lg ho]
  unfold realOracle checkedRoute
  simp only [StateT.run, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  obtain ⟨⟨i, hi⟩, x⟩ := q
  by_cases h0 : i = 0
  · subst h0
    simp only [ite_true, realRep]
    rw [show pubQuery (roExt J) ((⟨0, hi⟩ : Fin O.ops), x) s.ctx.extLog =
        (Ext.ofImpl 2 ![true, false] J 2).query false 0 x s.ctx.extLog from rfl,
      ext_query_zero _ _ _ _ _ _ (Or.inr rfl)]
    rw [PMF.map_comp, PMF.bind_map, PMF.map, PMF.map_bind]
    have hA : (Ext.ofImpl 2 ![true, false] J 2).answer = (Ext.ofImpl 2 ![true, false] J).answer :=
      rfl
    rw [hA]
    congr 1
    funext a
    have hb := fromBits_bitVec (ℓ κ) a
    cases h : (fromBits a : Option (BitVec (ℓ κ))) with
    | some b =>
      rw [h] at hb
      split_ifs at hb with hl
      · simp only [Option.map_some, Option.some.injEq] at hb
        simp [h, hl, hb]
      · simp at hb
    | none =>
      rw [h] at hb
      split_ifs at hb with hl
      · simp at hb
      · simp [h, hl]
  · have h2 : O.ops = 2 := rfl
    obtain rfl : i = 1 := by omega
    simp [pubQuery, Ext.query, roExt, Ext.ofImpl, realRep]

theorem real_preserve (ℓ : ℕ → ℕ) (κ : ℕ) (J : OracleImpl 2) (q : Fin O.ops × Bits)
    (s : GameState Unit) (hs : RealInv ℓ κ J s) (a : Bits) (s' : GameState Unit)
    (h : (a, s') ∈ (lazyHandler q s).support) : RealInv ℓ κ J s' := by
  obtain ⟨hc, hE, hv, lg, ho⟩ := hs
  rw [lazyHandler_real ℓ κ J q s hE hv lg ho] at h
  split_ifs at h with h0
  · simp only [PMF.support_map, Set.mem_image] at h
    obtain ⟨a0, -, h⟩ := h
    cases hb : (fromBits a0 : Option (BitVec (ℓ κ))) with
    | some b =>
      rw [hb] at h
      cases h
      exact ⟨hc, hE, hv, _, rfl⟩
    | none =>
      rw [hb] at h
      cases h
      exact ⟨hc, hE, hv, _, rfl⟩
  · simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨hc, hE, hv, lg, ho⟩

/-- The checked program as a run against `realOracle`, on the joint state. -/
theorem progProb_checkedProg (ℓ : ℕ → ℕ) (κ : ℕ) (J : OracleImpl 2) (p : OProg Bool) :
    progProb (roExt J) (checkedProg ℓ κ p) =
      prob (ProbOracleComp.runWith (realOracle ℓ κ J) p (false, [])) fun y => y.2.1 || y.1 := by
  unfold progProb checkedProg
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret]
  simp only [ProbOracleComp.runWith_pure]
  rw [PMF.bind_map, ← PMF.bind_pure_comp]
  have hν : ∀ ν : PMF (Bool × Bool × List ExtEntry),
      ((ν.bind ((fun x : (Bool × Bool) × List ExtEntry => PMF.pure (x.1.2 || x.1.1, x.2)) ∘
        fun x => ((x.1, x.2.1), x.2.2))).bind (PMF.pure ∘ Prod.fst)) =
        ν.map fun y => y.2.1 || y.1 := by
    intro ν
    simp [PMF.bind_bind, Function.comp_def, PMF.map]
  rw [hν, prob_map]
  rfl

/-- **The real `Lazy` runs the checked program** against `J`: `H` answers with `Hash` on the same
history (`Call.oracle 0`, a query of index `0` recorded like a public one). -/
theorem lazy_real (ℓ : ℕ → ℕ) (κ : ℕ) (J : OracleImpl 2) (w : Bits) (p : OProg Bool) :
    prob ((lazyGame ℓ κ true).runStrategy w (toStrategy p) (Ext.ofImpl 2 ![true, false] J))
        (Result.guess true) =
      progProb (roExt J) (checkedProg ℓ κ p) := by
  have hs0 : RealInv ℓ κ J (state0 ℓ κ true (Ext.ofImpl 2 ![true, false] J)) :=
    ⟨rfl, rfl, rfl, [], rfl⟩
  have hsupp : ∀ x ∈ (ProbOracleComp.runWith lazyHandler p
      (state0 ℓ κ true (Ext.ofImpl 2 ![true, false] J))).support, RealInv ℓ κ J x.2 :=
    fun x hx => ProbOracleComp.runWith_invariant lazyHandler (RealInv ℓ κ J)
      (real_preserve ℓ κ J) p _ hs0 x.1 x.2 hx
  rw [runStrategy_lazy ℓ κ true _ w p fun x hx => (hsupp x hx).1, prob_map]
  have key := ProbOracleComp.runWith_map_state_of_invariant lazyHandler
    (realOracle ℓ κ J) realRep (RealInv ℓ κ J) (real_preserve ℓ κ J)
    (fun q s hs => real_step ℓ κ J q s hs) p _ hs0
  have h0 : realRep (state0 ℓ κ true (Ext.ofImpl 2 ![true, false] J)) = (false, []) := rfl
  rw [h0] at key
  have hev : (Result.guess true ∘ fun x : Bool × GameState Unit =>
      (⟨if x.1 then [true] else [false], .done (), x.2.ctx⟩ : Result Unit)) =
      (fun y : Bool × Bool × List ExtEntry => y.2.1 || y.1) ∘
        (fun x : Bool × GameState Unit => (x.1, realRep x.2)) := by
    funext x
    cases h : x.1 <;> cases hf : x.2.ctx.faulted <;> simp [Result.guess, realRep, h, hf]
  rw [hev, ← prob_map]
  erw [key]
  rw [progProb_checkedProg]

/-! ### The bridge for checked programs -/

/-- `Random` for the checked program: `lazy_real`, `lazy_ideal`, `lazy_admissible` and
`random_of_holds`. -/
theorem checked_bridge {ℓ : ℕ → ℕ} {J : ℕ → OracleImpl 2} (hJ : (RandomOracle ℓ).Holds J)
    (κ : ℕ) (p : OProg Bool) :
    progProb (roExt (J κ)) (checkedProg ℓ κ p) = progProb (roExt (lazyImpl ℓ κ)) p := by
  have h := random_of_holds hJ κ (toStrategy p) (lazy_admissible ℓ κ true _ _ _)
    (lazy_admissible ℓ κ false _ _ _)
  unfold advantageS at h
  rw [lazy_real, lazy_ideal] at h
  have := abs_nonpos_iff.mp h
  linarith

/-! ### Probabilities of Boolean events -/

theorem prob_congr_fun {β : Type} (μ : PMF β) {E E' : β → Bool} (h : ∀ x, E x = E' x) :
    prob μ E = prob μ E' := by
  rw [funext h]

theorem prob_nonneg {β : Type} (μ : PMF β) (E : β → Bool) : 0 ≤ prob μ E :=
  ENNReal.toReal_nonneg

theorem prob_true {β : Type} (μ : PMF β) : prob μ (fun _ => true) = 1 := by
  unfold prob
  simp only [Set.ofPred_true]
  rw [(PMF.toOuterMeasure_apply_eq_one_iff μ Set.univ).mpr (Set.subset_univ _)]
  rfl

theorem prob_split {β : Type} (μ : PMF β) (E F : β → Bool) :
    prob μ E = prob μ (fun x => E x && F x) + prob μ (fun x => E x && !F x) := by
  unfold prob
  rw [← ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  congr 1
  simp only [PMF.toOuterMeasure_apply]
  rw [← tsum_add]
  refine tsum_congr fun x => ?_
  cases hE : E x <;> cases hF : F x <;> simp [Set.indicator, hE, hF]

theorem prob_eq_of_apply {β : Type} (μ ν : PMF β) (E : β → Bool)
    (h : ∀ x, E x = true → μ x = ν x) : prob μ E = prob ν E := by
  unfold prob
  congr 1
  simp only [PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : E x = true
  · simp [Set.indicator, hx, h x hx]
  · simp [Set.indicator, hx]

/-! ### No invalid answer -/

theorem realOracle_eq (ℓ : ℕ → ℕ) (κ : ℕ) (J : OracleImpl 2) (q : Fin O.ops × Bits)
    (st : Bool × List ExtEntry) :
    realOracle ℓ κ J q st = (pubQuery (roExt J) q st.2).map fun x =>
      if q.1.val = 0 ∧ x.1.length ≠ ℓ κ then ([], true, x.2) else (x.1, st.1, x.2) := by
  unfold realOracle checkedRoute
  simp only [StateT.run, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  rw [PMF.map_bind, PMF.map]
  congr 1
  funext x
  split_ifs with h <;> simp [h]

/-- The unchecked program with a flag raised by the first invalid `Hash` answer. -/
noncomputable def flagOracle (ℓ : ℕ → ℕ) (κ : ℕ) (J : OracleImpl 2) (q : Fin O.ops × Bits) :
    StateT (Bool × List ExtEntry) PMF Bits := fun st =>
  (pubQuery (roExt J) q st.2).map fun x =>
    (x.1, st.1 || decide (q.1.val = 0 ∧ x.1.length ≠ ℓ κ), x.2)

theorem progProb_flag (ℓ : ℕ → ℕ) (κ : ℕ) (J : OracleImpl 2) (p : OProg Bool) :
    progProb (roExt J) p =
      prob (ProbOracleComp.runWith (flagOracle ℓ κ J) p (false, [])) fun y => y.1 := by
  have key := ProbOracleComp.runWith_map_state (flagOracle ℓ κ J) (pubQuery (roExt J)) Prod.snd
    (fun q s => by
      simp only [flagOracle, PMF.map_comp, Function.comp_def]
      exact PMF.map_id _) p (false, [])
  unfold progProb
  rw [show ((false, []) : Bool × List ExtEntry).2 = [] from rfl] at key
  rw [← key, PMF.map_comp, prob_map]
  rfl

/-- Two handlers that agree until a bad state (bad states being absorbing for both) give the
same probability to every outcome with a good final state. -/
theorem runWith_apply_of_untilBad {Query σ α : Type} {spec : Query → Type}
    (first second : (q : Query) → StateT σ PMF (spec q)) (bad : σ → Prop)
    (agree : ∀ q s, ¬bad s → ∀ a s', ¬bad s' → first q s (a, s') = second q s (a, s'))
    (absorb₁ : ∀ q s, bad s → ∀ a s', (a, s') ∈ (first q s).support → bad s')
    (absorb₂ : ∀ q s, bad s → ∀ a s', (a, s') ∈ (second q s).support → bad s')
    (program : ProbOracleComp spec α) (s : σ) (a : α) (s' : σ) (hs' : ¬bad s') :
    ProbOracleComp.runWith first program s (a, s') =
      ProbOracleComp.runWith second program s (a, s') := by
  induction program using ProbOracleComp.induction generalizing s with
  | pure b => rfl
  | sample_bind n cont ih =>
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind,
      PMF.bind_apply, PMF.bind_apply]
    exact tsum_congr fun i => by rw [ih i s]
  | query_bind q cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_query, PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun y => ?_
    by_cases hy : bad y.2
    · have hzero (h : (q : Query) → StateT σ PMF (spec q))
          (habs : ∀ q s, bad s → ∀ a s', (a, s') ∈ (h q s).support → bad s') :
          ProbOracleComp.runWith h (cont y.1) y.2 (a, s') = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hmem =>
          hs' (ProbOracleComp.runWith_invariant h bad habs (cont y.1) y.2 hy a s' hmem)
      rw [hzero first absorb₁, hzero second absorb₂, mul_zero, mul_zero]
    · by_cases hs : bad s
      · have hzero (h : (q : Query) → StateT σ PMF (spec q))
            (habs : ∀ q s, bad s → ∀ a s', (a, s') ∈ (h q s).support → bad s') :
            h q s y = 0 :=
          (PMF.apply_eq_zero_iff _ _).mpr fun hmem => hy (habs q s hs y.1 y.2 hmem)
        rw [hzero first absorb₁, hzero second absorb₂, zero_mul, zero_mul]
      · rw [show y = (y.1, y.2) from rfl, agree q s hs y.1 y.2 hy, ih y.1 y.2]

theorem untilBad_apply (ℓ : ℕ → ℕ) (κ : ℕ) (J : OracleImpl 2) (p : OProg Bool)
    (s : Bool × List ExtEntry) (b : Bool) (s' : Bool × List ExtEntry) (hs' : s'.1 = false) :
    ProbOracleComp.runWith (realOracle ℓ κ J) p s (b, s') =
      ProbOracleComp.runWith (flagOracle ℓ κ J) p s (b, s') := by
  refine runWith_apply_of_untilBad _ _ (fun st => st.1 = true) ?_ ?_ ?_ p s b s' (by simp [hs'])
  · intro q s hs a s' hs'
    have hs1 : s.1 = false := by simpa using hs
    have hs1' : s'.1 = false := by simpa using hs'
    rw [realOracle_eq]
    unfold flagOracle
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun x => ?_
    by_cases hinv : q.1.val = 0 ∧ x.1.length ≠ ℓ κ
    · have h1 : (a, s') ≠ (([] : Bits), true, x.2) := by
        intro h; cases h; simp at hs1'
      have h2 : (a, s') ≠ (x.1, s.1 || decide (q.1.val = 0 ∧ x.1.length ≠ ℓ κ), x.2) := by
        intro h; cases h; simp [hinv] at hs1'
      rw [ite_eq_left hinv, ite_eq_right h1, ite_eq_right h2]
    · have hd : decide (q.1.val = 0 ∧ x.1.length ≠ ℓ κ) = false := decide_eq_false hinv
      rw [ite_eq_right hinv, hd, hs1]
      rfl
  · intro q s hs a s' hx
    rw [realOracle_eq] at hx
    obtain ⟨y, -, hy⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    split_ifs at hy
    · cases hy; rfl
    · cases hy; exact hs
  · intro q s hs a s' hx
    obtain ⟨y, -, hy⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    cases hy
    simp only at hs ⊢
    rw [hs]
    rfl

/-- **No invalid answer**: applied to `p` and to `!p`, `checked_bridge` gives probabilities
summing to `1 + Pr[some Hash answer is invalid]` on the left and to `1` on the right. -/
theorem checked_eq {ℓ : ℕ → ℕ} {J : ℕ → OracleImpl 2} (hJ : (RandomOracle ℓ).Holds J)
    (κ : ℕ) (p : OProg Bool) :
    progProb (roExt (J κ)) (checkedProg ℓ κ p) = progProb (roExt (J κ)) p := by
  set p' : OProg Bool := (fun b => !b) <$> p with hp'
  have hA := checked_bridge hJ κ p
  have hB := checked_bridge hJ κ p'
  -- against the lazy oracle, `p` and `p'` return `true` with total probability `1`
  have hL : progProb (roExt (lazyImpl ℓ κ)) p + progProb (roExt (lazyImpl ℓ κ)) p' = 1 := by
    unfold progProb
    rw [hp', ProbOracleComp.runWith_map, PMF.map_comp, prob_map, prob_map]
    have h := prob_split (ProbOracleComp.runWith (pubQuery (roExt (lazyImpl ℓ κ))) p [])
      (fun _ => true) (fun x => x.1)
    rw [prob_true] at h
    rw [h]
    congr 1
  rw [progProb_checkedProg] at hA hB
  rw [hp', ProbOracleComp.runWith_map, prob_map] at hB
  set c := ProbOracleComp.runWith (realOracle ℓ κ (J κ)) p (false, []) with hc
  have h1 := prob_split c (fun y => y.2.1 || y.1) (fun y => y.2.1)
  have h2 := prob_split c ((fun y : Bool × Bool × List ExtEntry => y.2.1 || y.1) ∘
    Prod.map (fun b => !b) id) (fun y => y.2.1)
  have h3 := prob_split c (fun _ => true) (fun y => y.2.1)
  have h4 := prob_split c (fun y => !y.2.1) (fun y => y.1)
  rw [prob_true] at h3
  have e1 : prob c (fun y => (y.2.1 || y.1) && y.2.1) = prob c (fun y => y.2.1) :=
    prob_congr_fun c fun y => by cases y.2.1 <;> cases y.1 <;> rfl
  have e2 : prob c (fun y => (y.2.1 || y.1) && !y.2.1) = prob c (fun y => !y.2.1 && y.1) :=
    prob_congr_fun c fun y => by cases y.2.1 <;> cases y.1 <;> rfl
  have e3 : prob c (fun y => ((fun y : Bool × Bool × List ExtEntry => y.2.1 || y.1) ∘
      Prod.map (fun b => !b) id) y && y.2.1) = prob c (fun y => y.2.1) :=
    prob_congr_fun c fun y => by
      rcases y with ⟨b, f, l⟩; cases b <;> cases f <;> rfl
  have e4 : prob c (fun y => ((fun y : Bool × Bool × List ExtEntry => y.2.1 || y.1) ∘
      Prod.map (fun b => !b) id) y && !y.2.1) = prob c (fun y => !y.2.1 && !y.1) :=
    prob_congr_fun c fun y => by
      rcases y with ⟨b, f, l⟩; cases b <;> cases f <;> rfl
  have e5 : prob c (fun y => true && y.2.1) = prob c (fun y => y.2.1) :=
    prob_congr_fun c fun y => rfl
  have e6 : prob c (fun y => true && !y.2.1) = prob c (fun y => !y.2.1) :=
    prob_congr_fun c fun y => rfl
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  rw [e5, e6] at h3
  have hbad : prob c (fun y => y.2.1) = 0 := by linarith
  -- the checked and the flagged runs agree on the runs with no invalid answer
  rw [progProb_checkedProg, progProb_flag ℓ κ (J κ), ← hc, h1, hbad, zero_add]
  set u := ProbOracleComp.runWith (flagOracle ℓ κ (J κ)) p (false, []) with hu
  have hgood : ∀ E : Bool × Bool × List ExtEntry → Bool, (∀ y, E y = true → y.2.1 = false) →
      prob c E = prob u E := fun E hE =>
    prob_eq_of_apply c u E fun y hy => by
      rcases y with ⟨b, s'⟩
      exact untilBad_apply ℓ κ (J κ) p (false, []) b s' (hE _ hy)
  have g1 := prob_split u (fun y => y.1) (fun y => y.2.1)
  have g2 := prob_split u (fun _ => true) (fun y => y.2.1)
  have g3 := prob_split u (fun y => y.2.1) (fun y => y.1)
  rw [prob_true] at g2
  have hnb : prob c (fun y => !y.2.1) = prob u (fun y => !y.2.1) :=
    hgood _ fun y hy => by simpa using hy
  have e7 : prob u (fun y => true && y.2.1) = prob u (fun y => y.2.1) :=
    prob_congr_fun u fun y => rfl
  have e8 : prob u (fun y => true && !y.2.1) = prob u (fun y => !y.2.1) :=
    prob_congr_fun u fun y => rfl
  rw [e7, e8] at g2
  have hbadu : prob u (fun y => y.2.1) = 0 := by linarith
  have e9 : prob u (fun y => y.1 && y.2.1) = prob u (fun y => y.2.1 && y.1) :=
    prob_congr_fun u fun y => Bool.and_comm _ _
  have e10 : prob u (fun y => y.1 && !y.2.1) = prob u (fun y => !y.2.1 && y.1) :=
    prob_congr_fun u fun y => Bool.and_comm _ _
  rw [e9, e10] at g1
  have hz : prob u (fun y => y.2.1 && y.1) = 0 := by
    have := prob_nonneg u (fun y => y.2.1 && y.1)
    have := prob_nonneg u (fun y => y.2.1 && !y.1)
    linarith
  rw [g1, hz, zero_add]
  exact hgood _ fun y hy => by simpa using (Bool.and_eq_true _ _).mp hy |>.1

end SigabaNeo.MerklePuzzle.Interface
