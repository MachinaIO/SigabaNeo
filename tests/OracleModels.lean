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

-- The words given to the machines are the public widths in the declared order.
private theorem width_bitvec (b : ℕ) : (⨆ x : BitVec b, (bits x).length) = b := by
  have hw (x : BitVec b) : (bits x).length = b :=
    List.length_ofFn (f := fun i : Fin b ↦ x.getLsbD i)
  simp only [hw, ciSup_const]

example (κ : ℕ) :
    (IdealObfuscationInPrO L M n m F H δ p t s ok (fun _ ↦ Bits)).encodeParams κ =
      encodeTuple [bits (DSL.unary κ), bits (DSL.unary (L κ)), bits (DSL.unary (M κ)),
        bits (DSL.unary (n κ)), bits (DSL.unary (m κ))] := by
  rw [← width_bitvec (L κ), ← width_bitvec (M κ), ← width_bitvec (n κ), ← width_bitvec (m κ)]
  rfl

-- The program widths and the PrO widths, as well as the two security targets
-- and the simulator budget, can all differ.
example : IdealObfuscationInPrO L M n m F H δ p t s ok (fun _ ↦ Bits) =
    IdealObfuscation (fun κ ↦ BitVec (L κ)) (fun κ ↦ BitVec (M κ))
      (fun κ ↦ BitVec (n κ)) (fun κ ↦ BitVec (m κ)) (fun _ ↦ Bits) F δ.val t s
      [mediated (PseudorandomOracle n m H p) ok] := rfl

-- Instantiate the reusable family outside the module and join its allowed oracle.
private noncomputable def joined : Oracle :=
  Oracle.join (IdealObfuscationInPrO L M n m F H δ p t s ok (fun _ ↦ Bits)).oracles

variable (impl : ℕ → Impl IdealObfuscation.sig 4)

-- The game mediates all four channels. Direct calls by honest algorithms retain their
-- declared costs, regardless of the handle, tuple framing or even malformed input.
example : joined L M n m F H δ p t s ok =
    Oracle.join [mediated (PseudorandomOracle n m H p) ok] := rfl

-- The universal quantifier over the chosen oracle implementations is inhabited.
example : ∃ I, (joined L M n m F H δ p t s ok).Holds I := by
  obtain ⟨J, hJ⟩ := ok
  let K : ℕ → OracleImpl 0 := fun _ _ _ ↦ PMF.pure []
  exact ⟨fun κ ↦ (J κ).append (K κ), J, K, hJ, trivial, rfl⟩

example (i : Fin 4) (κ : ℕ) (q : Bits) :
    let O := joined L M n m F H δ p t s ok
    O.isPublic i = false ∧ O.cost κ (0 : Fin 4) q = 0 ∧
      O.cost κ (1 : Fin 4) q = κ + n κ ∧ O.cost κ (2 : Fin 4) q = κ + n κ ∧
      O.cost κ (3 : Fin 4) q = κ + n κ := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- An unmediated PrO has the right arity but would bypass the challenge handler.
example (I : ℕ → OracleImpl 4) :
    ¬ (IdealObfuscationInPrO L M n m F H δ p t s ok (fun _ ↦ Bits)).prop .Model
      (PseudorandomOracle n m H p) impl I := by
  intro h
  have hf : true = false := (h 0).2 (0 : Fin 4)
  contradiction

open IdealObfuscation

-- A Program call is forwarded with all prior reads and writes. The updated
-- history is visible to the next stage and to the game itself.
example (x y : Bits) (E box : Ext) (log : List ExtEntry) :
    (withSimulator box (Call.oracle 3 (bits (x, y)) : Call Bool)).run E log =
      (E.answer log (3, bits (x, y))).map fun r ↦
        ([r], log ++ [(3, bits (x, y), r)]) := by
  simp [withSimulator, Call.run, Call.oracle, Ext.query, PMF.map_comp, Function.comp_def]

example (x : Bits) (E box : Ext) (log : List ExtEntry) :
    (withSimulator box (Call.oracle 2 x : Call Bits)).run E log =
      (E.answer log (2, x)).map fun r ↦ ([r], log ++ [(2, x, r)]) := by
  simp [withSimulator, Call.run, Call.oracle, Ext.query, PMF.map_comp, Function.comp_def]

-- The simulator gets no real evaluation channel. Black-box queries cannot
-- alter the shared PrO history or expose it to the black box.
example (E box : Ext) (log : List ExtEntry) (q : Bits) :
    (withSimulator box (Call.oracle 1 q : Call Bits)).run E log =
      PMF.pure ([[]], log) := by
  simp [withSimulator, Call.run, Call.oracle, Ext.query, PMF.pure_map]

example (E box : Ext) (log : List ExtEntry) (q : Bits) :
    (withSimulator box (Call.oracle 0 q : Call Bits)).run E log =
      (box.answer [] (0, q)).map fun r ↦ ([r], log) := by
  simp [withSimulator, Call.run, Call.oracle, Ext.query, PMF.map_comp, Function.comp_def]

-- Observe exactly which external operation a game query issued.
private noncomputable def forward (stage : Prog Unit) (E : Ext) (i : Fin 8) (q : Bits) :=
  (stage.advance { ext := E }).bind fun r ↦
    (handler (i, q) ⟨r.2.1, r.2.2⟩).map fun a ↦
      (a.1, a.2.ctx.extLog, a.2.ctx.faulted)

-- Check the production game's actual channels. The next input can depend
-- first on the obfuscation and then on the preceding answer.
private noncomputable def adaptive {κ a : ℕ} (stage : Prog Unit) (E : Ext)
    (program : Bits) (hd : BitVec κ) (choose : Bits → BitVec a) :=
  (stage.advance { ext := E }).bind fun r ↦
    (handler ((7 : Fin 8), program) ⟨r.2.1, r.2.2⟩).bind fun c ↦
      (handler ((6 : Fin 8), bits (hd, choose c.1)) c.2).bind fun a ↦
        (handler ((6 : Fin 8), bits (hd, choose a.1)) a.2).map fun b ↦
          (c.1, a.1, b.1, b.2.ctx.varOf 0, b.2.ctx.faulted)

private theorem bind_fold {α β : Type} {d : PMF α} {a : α} {k : α → PMF β} {r : PMF β}
    (h : d = PMF.pure a) (hk : k a = r) : d.bind k = r := by rw [h, PMF.pure_bind, hk]

private theorem run_sim {β : Type} [Outs β] (box : Ext) (f : Call β)
    (k : β → Body) (c : Ctx) :
    (Drawable.body (withSimulator box f) k).eval c =
      ((withSimulator box f).run c.ext c.extLog).bind fun r ↦
        (match Outs.decodeOuts r.1 with
          | some a => k a
          | none => Body.fault).eval { c with extLog := r.2 } := by
  simp [withSimulator, Call.run, Drawable.body, Body.eval, Ctx.step, Call.step, PMF.bind_map,
    Function.comp_def]
  rfl

private theorem run_read {β : Type} [HasBits β] (i : ℕ) (x : Bits) (c : Ctx) :
    (Drawable.body (Call.oracle i x : Call β) Body.reply).eval c =
      (c.ext.query true i x c.extLog).map fun r ↦
        let d := { c with extLog := r.2 }
        match (fromBits r.1 : Option β) with
        | some a => (some (bits a), d)
        | none => (some [], { d with faulted := true }) := by
  simp [Call.oracle, Drawable.body, Call.step, Ctx.step, Body.eval,
    PMF.map, PMF.bind_bind, Function.comp_def]
  congr 1
  funext r
  cases (fromBits r.1 : Option β) <;> rfl

private noncomputable def boxFor (κ : ℕ) (P : (F κ).Desc) : Ext :=
  { ops := 1, answer := fun _ q ↦ PMF.pure (match (fromBits q.2 : Option (BitVec (L κ))) with
    | some x => bits ((F κ).eval P x)
    | none => []) }

private abbrev Sim := ℕ → Machine 4

-- Extract the continuation by definitional equality, without assuming that
-- the obfuscation scheme is secure or that particular simulators exist.
example (I : ℕ → OracleImpl 4) :
    let X := IdealObfuscationInPrO L M n m F H δ p t s ok (fun _ ↦ Bits)
    let O := mediated (PseudorandomOracle n m H p) ok
    ∃ stage : Sim → Sim → Sim → (j : ℕ) → Bool → BitVec j → Prog Unit,
      (X.prop .IdealSecure O impl I =
        ∃ S₁ : Sim, WithinCost S₁ O.queryCost s ∧
        ∃ S₂ : Sim, WithinCost S₂ O.queryCost s ∧
        ∃ S₃ : Sim, WithinCost S₃ O.queryCost s ∧
          DecisionHard 8 (fun j ↦ Ext.advCost O j)
            (fun j real ↦ Drawable.prog (uniform (BitVec j)) fun key ↦
              Drawable.prog (Call.oracle 0 (bits key) : Call (BitVec j)) (stage S₁ S₂ S₃ j real))
            X.encodeParams (fun j ↦ Ext.of O (I j)) t) ∧
      (∀ (S₁ S₂ S₃ : Sim) (κ : ℕ) (real : Bool) (hd k h : BitVec κ) (x : BitVec (n κ))
        (y : BitVec (m κ)) (E : Ext) (_ : E.advOps = 4) (_ : E.ops = 4),
        let g := stage S₁ S₂ S₃ κ real hd
        -- The matching key is accepted. It triggers an ordinary generation query.
        (E.answer [] (0, bits k) = PMF.pure (bits hd) →
          forward g E 5 (bits k) = PMF.pure (bits hd, [(0, bits k, bits hd)], false)) ∧
        -- No table or simulator call in the real branch or at another handle.
        (real = true ∨ h ≠ hd →
          E.answer [] (1, bits (h, x)) = PMF.pure (bits y) →
          forward g E 6 (bits (h, x)) =
            PMF.pure (bits y, [(1, bits (h, x), bits y)], false))) ∧
      ∀ (S₁ S₂ S₃ : Sim) (κ : ℕ) (hd : BitVec κ) (P : (F κ).Desc)
        (choose : Bits → BitVec (n κ)) (c u v w : Bits) (y z : BitVec (m κ))
        (E : Ext) (_ : E.advOps = 4) (_ : E.ops = 4) (l₀ l₁ l₂ : List ExtEntry),
        let box := boxFor L M F κ P
        let init := withSimulator box (Call.ofMachine (S₂ κ) (X.encodeParams κ)
          [bits hd, [], bits (DSL.unary (bits P).length)] : Call (Bits × Bits))
        let onQuery := fun st x ↦ withSimulator box (Call.ofMachine (S₃ κ)
          (X.encodeParams κ) [bits hd, st, bits (choose x)] : Call Bits)
        init.run E [] = PMF.pure ([c, u], l₀) →
        (onQuery u c).run E l₀ = PMF.pure ([v], l₁) →
        E.answer l₁ (2, bits (choose c)) = PMF.pure (bits y) →
        (onQuery v (bits y)).run E (l₁ ++ [(2, bits (choose c), bits y)]) =
          PMF.pure ([w], l₂) →
        E.answer l₂ (2, bits (choose (bits y))) = PMF.pure (bits z) →
        adaptive (stage S₁ S₂ S₃ κ false hd) E (bits P) hd choose =
          PMF.pure (c, bits y, bits z, w, false) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · intro S₁ S₂ S₃ κ real hd k h x y E hA hE g
    constructor
    · intro hGen
      simp [forward, g, handler, answerOracle, hA, Prog.advance, Prog.var, Prog.readVar,
        Body.args, Body.readVar, Ctx.varOf, Ctx.record, Answerable.answer,
        run_read, hE, Ext.query, PMF.pure_map, hGen]
    · intro cond hEval
      simp [forward, g, handler, answerOracle, hA, Prog.advance, Prog.var, Prog.readVar,
        Body.eval, Body.args, Body.readVar, Ctx.varOf, Ctx.record, Answerable.answer,
        run_read, hE, Ext.query, PMF.pure_map, cond, hEval]
  intro S₁ S₂ S₃ κ hd P choose c u v w y z E hA hE l₀ l₁ l₂ box init onQuery h₂ h₃ hy h₃' hz
  dsimp only [box, init, onQuery, boxFor, IdealObfuscationInPrO, IdealObfuscation,
    PrimitiveSpec.toPrimitive] at h₂ h₃ h₃'
  simp at h₂ h₃ h₃'
  simp [adaptive, handler, answerOracle, hA, Prog.advance, Prog.var, Prog.readVar, Ctx.varOf,
    Ctx.setVarOf, Ctx.logOf, Ctx.record, Body.eval, Body.args, Body.readVar, Body.assign,
    Body.reply, Answerable.answer, run_sim, PMF.pure_bind, Outs.decodeOuts]
  refine bind_fold (a := ([c, u], l₀)) ?_ ?_
  · convert h₂ using 4
    · funext _ q
      cases h : (fromBits q.2 : Option (BitVec (L κ))) <;> rfl
    · rfl
  simp [Body.eval, Body.args, Ctx.varOf, Ctx.setVarOf, run_sim, hA]
  refine bind_fold (a := ([v], l₁)) ?_ ?_
  · convert h₃ using 4
    · funext _ q
      cases h : (fromBits q.2 : Option (BitVec (L κ))) <;> rfl
    · rfl
  simp [Body.eval, Body.args, Ctx.varOf, Ctx.setVarOf, run_sim, hA, run_read, hE,
    Ext.query, PMF.pure_map, hy, Outs.decodeOuts, PMF.pure_bind]
  rw [PMF.map_comp, PMF.map_bind]
  refine bind_fold (a := ([w], l₂)) ?_ ?_
  · convert h₃' using 4
    · funext _ q
      cases h : (fromBits q.2 : Option (BitVec (L κ))) <;> rfl
    · rfl
  simp [Body.eval, Ctx.setVarOf, run_read, hE, Ext.query, PMF.pure_map, hz]

end SigabaNeo.Tests.OracleModels
