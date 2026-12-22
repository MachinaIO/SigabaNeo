import SigabaNeoStd
import SigabaNeoStd.Foundations.RandomOracle.Implementation

/-! Exercise the public PrO and ideal-obfuscation declarations through the std import. -/

namespace SigabaNeo.Tests.OracleModels

open SigabaNeo.DSL SigabaNeo.Foundations Filter

variable (L M n m : ℕ → ℕ)
  (F : (κ : ℕ) → FunctionClass (BitVec (L κ)) (BitVec (M κ)))
  (H : (κ : ℕ) → BitVec κ → BitVec (n κ) → BitVec (m κ))
  (δ : {e : ℕ → ℝ // (∀ κ, 0 ≤ e κ) ∧ ∀ d : ℕ, ∀ᶠ κ in atTop, e κ ≤ 1 / (κ : ℝ) ^ d})
  (p t s : Growth)

-- Public and private calls interleave through the real DSL interpreter.
private abbrev Queries (ops : ℕ) := Cslib.ProbOracleComp (fun _ : Fin ops × Bits ↦ Bits)
private def ask {ops : ℕ} (i : Fin ops) (q : Bits) : Queries ops Bits :=
  Cslib.ProbOracleComp.query (spec := fun _ : Fin ops × Bits ↦ Bits) (i, q)

private noncomputable def interact {α σ : Type} {ops : ℕ} (M : StatefulOracle ops σ)
    (pub : Fin ops → Bool) (prog : Queries ops α) :=
  (Cslib.ProbOracleComp.runWith
    (fun q ↦ (Ext.ofImpl ops pub M.toImpl).query true q.1.val q.2) prog []).map Prod.fst

example : ∃! I, (RandomOracle m).Holds I :=
  ⟨fun κ ↦ (RandomOracle.model m κ).toImpl, rfl, fun _ h ↦ h⟩

example (κ : ℕ) (log : List ExtEntry) (q : Bits) :
    (Ext.of (RandomOracle m) (RandomOracle.model m κ).toImpl).query false 1 q log =
      PMF.pure ([], log) := rfl

-- A successful Program fixes the point. It cannot be overwritten.
example (κ : ℕ) (x : Bits) (y z : BitVec (m κ)) :
    interact (RandomOracle.model m κ) ![true, false] (do
      let a ← ask 1 (encodeTuple [x, bits y])
      let b ← ask 1 (encodeTuple [x, bits z])
      let c ← ask 0 x
      return (a, b, c)) = PMF.pure (bits true, bits false, bits y) := by
  rw [interact, StatefulOracle.runWith_toImpl]
  simp [ask, RandomOracle.model, StatefulOracle.encode, PMF.map]

-- A first read fixes an independent uniform value and blocks subsequent writes.
example (κ : ℕ) (x : Bits) (z : BitVec (m κ)) :
    interact (RandomOracle.model m κ) ![true, false] (do
      let a ← ask 0 x
      let b ← ask 1 (encodeTuple [x, bits z])
      let c ← ask 0 x
      return (a, b, c)) =
        (uniform (BitVec (m κ))).map fun y ↦ (bits y, bits false, bits y) := by
  rw [interact, StatefulOracle.runWith_toImpl]
  simp [ask, RandomOracle.model, StatefulOracle.encode, PMF.map, Function.comp_def]

-- A concrete problem fills a primitive's named settings in any order.
sigaba problem SizedPRF : StrongPRF where
  ℓ_out := fun κ ↦ κ + 1
  ℓ_in := fun κ ↦ 2 * κ
  implementation := ?
  cost Eval := ?
  Pseudorandom.t := growth(2 ^ κ)

example : SizedPRF = StrongPRFProblem (fun κ ↦ 2 * κ) (fun κ ↦ κ + 1) := rfl

-- A problem can allow the ordinary and mediated views of the same named model.
private theorem roExists : ∃ I, (RandomOracle id).Holds I :=
  ⟨RandomOracle.lazySampling id, RandomOracle.holds_lazySampling id⟩

sigaba problem AccessModes : StrongPRF where
  ℓ_in := id
  ℓ_out := id
  implementation := ?
  cost Eval := ?
  Pseudorandom.t := growth(2 ^ κ)
  oracles
    ViaGame := RandomOracle (mediated := roExists)
      ℓ := id
    Direct := RandomOracle
      ℓ := id

example : AccessModes.oracles = [mediated (RandomOracle id) roExists, RandomOracle id] := rfl

example : (PseudorandomOracle n m H p).isPublic = ![true, true, false, false] := rfl

-- The two calls use the very same permutation. The second input depends on
-- the first reply. This identity uses no hidden-key security assumption.
example (κ : ℕ) (k : BitVec κ) (x : BitVec (n κ)) :
    interact (PseudorandomOracle.model n m H p κ) ![true, true, false, false] (do
      let hd ← ask 0 (bits k)
      let y ← ask 1 (encodeTuple [hd, bits x])
      return (hd, y)) =
        (uniform (Equiv.Perm (BitVec κ))).map fun π ↦ (bits (π k), bits (H κ k x)) := by
  rw [interact, StatefulOracle.runWith_toImpl]
  simp [ask, PseudorandomOracle.model, StatefulOracle.encode, PMF.map, Function.comp_def]

-- A fixed permutation has a unique inverse, so a public forward call suffices
-- to check a proposed key. Averaging over a fresh permutation, the handle alone
-- has exactly the same distribution for every key, before any oracle queries.
example {κ : ℕ} (π : Equiv.Perm (BitVec κ)) (k hd : BitVec κ) :
    π k = hd ↔ k = π.symm hd := π.eq_symm_apply.symm

example {κ : ℕ} (k k' : BitVec κ) :
    (uniform (Equiv.Perm (BitVec κ))).map (fun π ↦ π k) =
      (uniform (Equiv.Perm (BitVec κ))).map (fun π ↦ π k') := by
  let e := (Equiv.swap k k').equivCongr (Equiv.refl (BitVec κ))
  have h : (uniform (Equiv.Perm (BitVec κ))).map e = uniform (Equiv.Perm (BitVec κ)) :=
    Cslib.Probability.PMF.uniformOfFintype_map_equiv e
  calc
    _ = ((uniform (Equiv.Perm (BitVec κ))).map e).map (fun π ↦ π k) := by rw [h]
    _ = _ := by simp [PMF.map_comp, Function.comp_def, e]

-- Private programming changes only ideal reads. It cannot override a point
-- or change the real answer, even when the caller holds the matching key.
example (κ : ℕ) (k : BitVec κ) (x : BitVec (n κ)) (y z : BitVec (m κ)) :
    interact (PseudorandomOracle.model n m H p κ) ![true, true, false, false] (do
      let hd ← ask 0 (bits k)
      let a ← ask 3 (encodeTuple [bits x, bits y])
      let b ← ask 3 (encodeTuple [bits x, bits z])
      let r ← ask 2 (bits x)
      let v ← ask 1 (encodeTuple [hd, bits x])
      return (a, b, r, v)) = PMF.pure (bits true, bits false, bits y, bits (H κ k x)) := by
  rw [interact, StatefulOracle.runWith_toImpl]
  simp [ask, PseudorandomOracle.model, StatefulOracle.encode, PMF.map, PMF.bind_const]

-- An ordinary first ideal read samples uniformly and blocks later programming.
example (κ : ℕ) (x : BitVec (n κ)) (y : BitVec (m κ)) :
    interact (PseudorandomOracle.model n m H p κ) ![true, true, false, false] (do
      let a ← ask 2 (bits x)
      let b ← ask 3 (encodeTuple [bits x, bits y])
      let c ← ask 2 (bits x)
      return (a, b, c)) =
        (uniform (BitVec (m κ))).map fun z ↦ (bits z, bits false, bits z) := by
  rw [interact, StatefulOracle.runWith_toImpl]
  simp [ask, PseudorandomOracle.model, StatefulOracle.encode, PMF.map, PMF.bind_const,
    Function.comp_def]

-- The distinguishing game has no programming channel. At the target, the ideal
-- evaluation calls the same private IdealEval used during obfuscation.
private noncomputable def hiddenKey (κ : ℕ) (real : Bool) : Prog Unit :=
  Prog.give (DSL.unary (n κ)) <|
  Prog.give (DSL.unary (m κ)) <|
  Prog.draw (uniform (BitVec κ)) fun k ↦
    Drawable.prog (Call.oracle 0 (bits k) : Call (BitVec κ)) fun hd ↦
      Prog.give hd <|
      Prog.oracle false (Body.args fun k' : BitVec κ ↦
        Answerable.answer (Call.oracle 0 (bits k') : Call (BitVec κ))) <|
      Prog.oracle false (Body.args fun hx : BitVec κ × BitVec (n κ) ↦
        if real || hx.1 != hd then
          Answerable.answer (Call.oracle 1 (bits hx) : Call (BitVec (m κ)))
        else Answerable.answer (Call.oracle 2 (bits hx.2) : Call (BitVec (m κ)))) (.done ())

example (I : ℕ → OracleImpl 4) (h : (PseudorandomOracle n m H p).Holds I) :
    DecisionHard 3 (fun _ _ ↦ 0) (hiddenKey n m) (fun κ ↦ bits (DSL.unary κ))
      (fun κ ↦ Ext.ofImpl 4 ![true, true, false, false] (I κ)) p :=
  h.2

variable (ok : ∃ I, (PseudorandomOracle n m H p).Holds I)

-- The words given to the machines are the security parameter and program widths only.
private theorem width_bitvec (b : ℕ) : (⨆ x : BitVec b, (bits x).length) = b := by
  have hw (x : BitVec b) : (bits x).length = b :=
    List.length_ofFn (f := fun i : Fin b ↦ x.getLsbD i)
  simp only [hw, ciSup_const]

private noncomputable def obfInPrO (L M n m : ℕ → ℕ)
    (F : (κ : ℕ) → FunctionClass (BitVec (L κ)) (BitVec (M κ)))
    (H : (κ : ℕ) → BitVec κ → BitVec (n κ) → BitVec (m κ))
    (δ : ℕ → ℝ) (p t s : Growth)
    (ok : ∃ I, (PseudorandomOracle n m H p).Holds I) : Primitive :=
  IdealObfuscation (fun κ ↦ BitVec (L κ)) (fun κ ↦ BitVec (M κ)) (fun _ ↦ Bits)
    F δ t s [mediated (PseudorandomOracle n m H p) ok]

-- The same primitive instantiates in the random oracle model with no extra slot.
private noncomputable def obfInRO (δ' : ℕ → ℝ) : Primitive :=
  IdealObfuscation (fun κ ↦ BitVec (L κ)) (fun κ ↦ BitVec (M κ)) (fun _ ↦ Bits)
    F δ' t s [mediated (RandomOracle id) roExists]

example (κ : ℕ) :
    (obfInPrO L M n m F H δ.val p t s ok).encodeParams κ =
      encodeTuple [bits (DSL.unary κ), bits (DSL.unary (L κ)), bits (DSL.unary (M κ))] := by
  rw [← width_bitvec (L κ), ← width_bitvec (M κ)]
  rfl

-- Instantiate the reusable family outside the module and join its allowed oracle.
private noncomputable def joined : Oracle :=
  Oracle.join (obfInPrO L M n m F H δ.val p t s ok).oracles

variable (impl : ℕ → Impl IdealObfuscation.sig 4)

example : joined L M n m F H δ p t s ok =
    Oracle.join [mediated (PseudorandomOracle n m H p) ok] := rfl

-- The universal quantifier over the chosen oracle implementations is inhabited.
example : ∃ I, (joined L M n m F H δ p t s ok).Holds I := by
  obtain ⟨J, hJ⟩ := ok
  let K : ℕ → OracleImpl 0 := fun _ _ _ ↦ PMF.pure []
  exact ⟨fun κ ↦ (J κ).append (K κ), J, K, hJ, trivial, rfl⟩

example (i : Fin 4) (κ : ℕ) (q : Bits) :
    let O := joined L M n m F H δ p t s ok
    O.advDirect i = false ∧ O.isPublic i = decide (i.val < 2) ∧
      O.cost κ (0 : Fin 4) q = 0 ∧
      O.cost κ (1 : Fin 4) q = κ + n κ ∧ O.cost κ (2 : Fin 4) q = κ + n κ ∧
      O.cost κ (3 : Fin 4) q = κ + n κ := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- An unmediated PrO has the right arity but would bypass `Query`.
example (I : ℕ → OracleImpl 4) :
    ¬ (obfInPrO L M n m F H δ.val p t s ok).prop .Model
      (PseudorandomOracle n m H p) impl I := by
  intro h
  have hf : true = false := (h 0).2 (0 : Fin 4)
  contradiction

-- `Call.withOracle` exposes only channel `0` (`box`) and never touches the real oracle log.
example (E box : Ext) (hBox : box.ops = 1) (log : List ExtEntry) (q : Bits) :
    (Call.withOracle box (Call.oracle 0 q : Call Bits)).run E log =
      (box.answer [] (0, q)).map fun r ↦ ([r], log) := by
  simp [Call.withOracle, Call.run, Call.oracle, Ext.query, hBox, PMF.map_comp, Function.comp_def]

example (E box : Ext) (hBox : box.ops = 1) (log : List ExtEntry) (q : Bits) :
    (Call.withOracle box (Call.oracle 1 q : Call Bits)).run E log =
      PMF.pure ([[]], log) := by
  simp [Call.withOracle, Call.run, Call.oracle, Ext.query, hBox]

-- Observe a single `Query` (channel `5`) in `RealOrIdeal`.
private noncomputable def forward (stage : Prog Unit) (E : Ext) (op : ℕ) (q : Bits) :=
  (stage.advance { ext := E }).bind fun r ↦
    (handler ((5 : Fin 7), bits (op, q)) ⟨r.2.1, r.2.2⟩).map fun a ↦
      (a.1, a.2.ctx.extLog, a.2.ctx.faulted)

-- Adaptive sequence in the ideal branch: pre-challenge `Query` (S₁), `Challenge` (S₂),
-- then two post-challenge `Query` calls (S₃) whose inputs depend on previous replies.
private noncomputable def adaptive (stage : Prog Unit) (E : Ext)
    (program q₀ : Bits) (choose : Bits → Bits) :=
  (stage.advance { ext := E }).bind fun r ↦
    (handler ((5 : Fin 7), bits ((0 : ℕ), q₀)) ⟨r.2.1, r.2.2⟩).bind fun a₀ ↦
      (handler ((6 : Fin 7), program) a₀.2).bind fun c ↦
        (handler ((5 : Fin 7), bits ((1 : ℕ), choose c.1)) c.2).bind fun a₁ ↦
          (handler ((5 : Fin 7), bits ((1 : ℕ), choose a₁.1)) a₁.2).map fun a₂ ↦
            (a₀.1, c.1, a₁.1, a₂.1, a₂.2.ctx.varOf 0, a₂.2.ctx.extLog, a₂.2.ctx.faulted)

private theorem bind_fold {α β : Type} {d : PMF α} {a : α} {k : α → PMF β} {r : PMF β}
    (h : d = PMF.pure a) (hk : k a = r) : d.bind k = r := by rw [h, PMF.pure_bind, hk]

private theorem run_sim {β : Type} [Outs β] (box : Ext) (f : Call β)
    (k : β → Body) (c : Ctx) :
    (Drawable.body (Call.withOracle box f) k).eval c =
      ((Call.withOracle box f).run c.ext c.extLog).bind fun r ↦
        (match Outs.decodeOuts r.1 with
          | some a => k a
          | none => Body.fault).eval { c with extLog := r.2 } := by
  simp [Call.withOracle, Call.run, Drawable.body, Body.eval, Ctx.step, Call.step, PMF.bind_map,
    Function.comp_def]
  rfl

private theorem run_pub_read {β : Type} [HasBits β] (i : ℕ) (x : Bits) (c : Ctx) :
    (Drawable.body (Call.publicOracle i x : Call β) Body.reply).eval c =
      (c.ext.query false i x c.extLog).map fun r ↦
        let d := { c with extLog := r.2 }
        match (fromBits r.1 : Option β) with
        | some a => (some (bits a), d)
        | none => (some [], { d with faulted := true }) := by
  simp [Call.publicOracle, Drawable.body, Call.step, Ctx.step, Body.eval,
    PMF.map, PMF.bind_bind, Function.comp_def]
  congr 1
  funext r
  cases (fromBits r.1 : Option β) <;> rfl

private noncomputable def boxFor (κ : ℕ) (P : (F κ).Desc) : Ext :=
  { ops := 1, answer := fun _ q ↦ PMF.pure (match (fromBits q.2 : Option (BitVec (L κ))) with
    | some x => bits ((F κ).eval P x)
    | none => []) }

private abbrev Sim := ℕ → Machine 4

-- Check both the real branch (forwarding public `op`s and ignoring private `op = 2`) and the ideal
-- branch (`S₁`, `S₂`, `S₃` answering `Query` and `Challenge` with empty `extLog`).
example (I : ℕ → OracleImpl 4) :
    let X := obfInPrO L M n m F H δ.val p t s ok
    let O := mediated (PseudorandomOracle n m H p) ok
    ∃ game : Sim → Sim → Sim → (j : ℕ) → Bool → Prog Unit,
      (X.prop .IdealSecure O impl I =
        ∃ S₁ : Sim, WithinCost S₁ O.queryCost s ∧
        ∃ S₂ : Sim, WithinCost S₂ O.queryCost s ∧
        ∃ S₃ : Sim, WithinCost S₃ O.queryCost s ∧
          DecisionHard 7 (fun j ↦ Ext.advCost O j) (game S₁ S₂ S₃)
            X.encodeParams (fun j ↦ Ext.of O (I j)) t) ∧
      (∀ (S₁ S₂ S₃ : Sim) (κ : ℕ) (q y : Bits) (E : Ext)
        (_ : E.advOps = 4) (_ : E.ops = 4) (_ : E.isPublic 0 = true) (_ : E.isPublic 1 = true),
        let g := game S₁ S₂ S₃ κ true
        (E.answer [] (0, q) = PMF.pure y →
          forward g E 0 q = PMF.pure (y, [(0, q, y)], false)) ∧
        (E.answer [] (1, q) = PMF.pure y →
          forward g E 1 q = PMF.pure (y, [(1, q, y)], false)) ∧
        forward g E 2 q = PMF.pure ([], [], false)) ∧
      ∀ (S₁ S₂ S₃ : Sim) (κ : ℕ) (P : (F κ).Desc) (q₀ : Bits) (choose : Bits → Bits)
        (r₀ u₀ c u₁ r₁ u₂ r₂ u₃ : Bits) (E : Ext) (_ : E.advOps = 4),
        let box := boxFor L M F κ P
        let pre := Call.withOracle {} (Call.ofMachine (S₁ κ) (X.encodeParams κ)
          [[], bits (0 : ℕ), q₀] : Call (Bits × Bits))
        let init := Call.withOracle box (Call.ofMachine (S₂ κ) (X.encodeParams κ)
          [u₀, bits (DSL.unary (bits P).length)] : Call (Bits × Bits))
        let post := fun st x ↦ Call.withOracle box (Call.ofMachine (S₃ κ) (X.encodeParams κ)
          [st, bits (1 : ℕ), choose x] : Call (Bits × Bits))
        pre.run E [] = PMF.pure ([r₀, u₀], []) →
        init.run E [] = PMF.pure ([c, u₁], []) →
        (post u₁ c).run E [] = PMF.pure ([r₁, u₂], []) →
        (post u₂ r₁).run E [] = PMF.pure ([r₂, u₃], []) →
        adaptive (game S₁ S₂ S₃ κ false) E (bits P) q₀ choose =
          PMF.pure (r₀, c, r₁, r₂, u₃, [], false) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · intro S₁ S₂ S₃ κ q y E hA hE hP0 hP1 g
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      simp [forward, g, handler, answerOracle, hA, Prog.advance, Prog.var, Prog.readVar,
        Body.eval, Body.args, Body.readVar, Ctx.varOf, Ctx.record, Answerable.answer,
        run_pub_read, hE, hP0, Ext.query, PMF.pure_map, h0, Oracle.isPublicOp, mediated,
        PseudorandomOracle]
    · intro h1
      simp [forward, g, handler, answerOracle, hA, Prog.advance, Prog.var, Prog.readVar,
        Body.eval, Body.args, Body.readVar, Ctx.varOf, Ctx.record, Answerable.answer,
        run_pub_read, hE, hP1, Ext.query, PMF.pure_map, h1, Oracle.isPublicOp, mediated,
        PseudorandomOracle]
    · simp [forward, g, handler, answerOracle, hA, Prog.advance, Prog.var, Prog.readVar,
        Body.eval, Body.args, Body.readVar, Body.reply, Ctx.varOf, Ctx.record, Answerable.answer,
        Oracle.isPublicOp, mediated, PseudorandomOracle]
  intro S₁ S₂ S₃ κ P q₀ choose r₀ u₀ c u₁ r₁ u₂ r₂ u₃ E hA box pre init post h₁ h₂ h₃ h₃'
  dsimp only [box, pre, init, post, boxFor, obfInPrO, IdealObfuscation,
    PrimitiveSpec.toPrimitive] at h₁ h₂ h₃ h₃'
  simp at h₁ h₂ h₃ h₃'
  simp [adaptive, handler, answerOracle, hA, Prog.advance, Prog.var, Prog.readVar, Ctx.varOf,
    Ctx.record, Body.eval, Body.args, Body.readVar, Body.assign, Body.reply, Answerable.answer,
    run_sim, PMF.pure_bind, Outs.decodeOuts, Oracle.isPublicOp, mediated, PseudorandomOracle]
  refine bind_fold (a := ([r₀, u₀], [])) ?_ ?_
  · exact h₁
  simp [Body.eval, Body.args, Ctx.varOf, Ctx.setVarOf, Ctx.logOf, run_sim, hA, Outs.decodeOuts,
    PMF.pure_bind]
  refine bind_fold (a := ([c, u₁], [])) ?_ ?_
  · convert h₂ using 4; funext _ q; cases h : (fromBits q.2 : Option (BitVec (L κ))) <;> rfl
  simp [Body.eval, Body.args, Ctx.varOf, Ctx.setVarOf, run_sim, hA, Outs.decodeOuts, PMF.pure_bind]
  refine bind_fold (a := ([r₁, u₂], [])) ?_ ?_
  · convert h₃ using 4; funext _ q; cases h : (fromBits q.2 : Option (BitVec (L κ))) <;> rfl
  simp [Body.eval, Body.args, Ctx.varOf, Ctx.setVarOf, run_sim, hA, Outs.decodeOuts, PMF.pure_bind]
  rw [PMF.map_comp, PMF.map_bind]
  refine bind_fold (a := ([r₂, u₃], [])) ?_ ?_
  · convert h₃' using 4; funext _ q; cases h : (fromBits q.2 : Option (BitVec (L κ))) <;> rfl
  simp [Body.eval, Ctx.setVarOf]

end SigabaNeo.Tests.OracleModels
