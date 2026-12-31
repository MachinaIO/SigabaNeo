import SigabaNeoStd.Primitives.PredicateEncryption
import PE.Utils.Game.Generic

/-!
# The attribute-hiding game of `PredicateEncryption` as an experiment with an abstract secret

`ahGame impl Sim pw isReal` is the game `AttributeHiding Sim isReal` of the primitive
`PredicateEncryption` (`PredicateEncryption.lean`) at one index, as the DSL elaborates it, for an implementation
without oracles (`attributeHiding_iff`: the requirement is `DecisionHard` of this game, by `Iff.rfl`).

For an implementation whose algorithms have the laws `KLaws` (stated with abstract objects `Pk`,
`Sk`, `Ct` and word encoders `encMPK`, `encMSK`, `encCT`), the game run against any adversary
`A : Program 3` (channel `0` messages, `1` the key oracle `KeyGenO`, `2` the oracle `Challenge`) has
exactly the observable law of the experiment `Generic.oracle (lazySpecK isReal)` run against the
same adversary (`runK_eq`): the guess of the adversary and whether some `require` failed. The
challenger of `lazySpecK` draws `(mpk, msk)` at the selection of `x`, answers key queries with the
key law `keyS (mpk, msk) C`, which may read the whole secret (a sampler run with a trapdoor), and
the challenge with a fresh draw of `encW mpk x μ` (real) or `simW mpk` (ideal).

* `guessProbK_eq`: the guess probability of the game is that of the experiment;
* `admissibleK_iff`: an adversary is admissible exactly when the experiment's flag `bad` stays
  down with probability `1`.

A key law of the public key only, `keyW mpk C`, is the case `keyS v = keyW v.1`: the laws `Laws`,
the challenger `lazySpec` (`lazySpec_eq`) and `run_eq`, `guessProb_eq`, `admissible_iff`.

The proof couples the two challengers query by query (`runWith_couple`): before the selection the
game waits at its `receive`, after it the state of the game is a fixed function of the selected
attribute, the secret, the logs of the two game oracles and the flag (`postState`).
-/

namespace AdvancedCryptography.ExpLUT

open SigabaNeo.Primitives

open SigabaNeo SigabaNeo.DSL Cslib Cslib.Probability AdvancedCryptography.PE

/-! ### A coupling of two stateful oracles -/

section Couple

variable {Q : Type} {spec : Q → Type} {S S' : Type}

/-- **Coupled oracles**: if on related states every answer of `o'` is the answer of `o` with the
state a function of `o`'s answer and state, related again, the two runs end related; any two
continuations that agree on related states give the same law. -/
theorem runWith_couple (o : (q : Q) → StateT S PMF (spec q)) (o' : (q : Q) → StateT S' PMF (spec q))
    (R : S' → S → Prop)
    (step : ∀ q s' s, R s' s → ∃ upd : spec q × S → S',
      o' q s' = (o q s).map (fun r => (r.1, upd r)) ∧ ∀ r ∈ (o q s).support, R (upd r) r.2)
    {α β : Type} (F : α × S' → PMF β) (G : α × S → PMF β)
    (hFG : ∀ a s' s, R s' s → F (a, s') = G (a, s)) (prog : ProbOracleComp spec α) :
    ∀ s' s, R s' s →
      (ProbOracleComp.runWith o' prog s').bind F = (ProbOracleComp.runWith o prog s).bind G := by
  induction prog using ProbOracleComp.induction with
  | pure a => intro s' s h; simpa using hFG a s' s h
  | sample_bind n cont ih =>
    intro s' s h
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
      PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun i => by simpa using ih i s' s h)
  | query_bind q cont ih =>
    intro s' s h
    obtain ⟨upd, he, hR⟩ := step q s' s h
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, he, PMF.bind_map,
      PMF.bind_bind]
    exact PMF.bind_congr_on_support _ _ _ fun r hr => by
      simpa [Function.comp_def] using ih r.1 (upd r) r.2 (hR r hr)

end Couple

/-! ### The game -/

/-- Implementations of `PredicateEncryption` without oracles. -/
abbrev AImpl := Impl PredicateEncryption.sig (Oracle.join []).ops

/-- The tuple every algorithm receives first. -/
noncomputable def pwOf (κ : ℕ) : Bits :=
  encodeTuple [bits (unary κ), bits (unary κ), bits ([] : Bits)]

variable (U : Universe) (P : FunctionClass U.Attr Bool) (impl : AImpl) (Sim : Program)
  (pw : Bits)

/-- The oracle `KeyGenO` of the game, for the attribute `x` and the secret key word `msk`. -/
noncomputable def keyBody (x : U.Attr) (msk : Bits) : Bits → Body :=
  Body.args fun (C : P.Desc) => Body.require (¬ P.eval C x = true)
    (Answerable.answer (Call.ofImpl impl PredicateEncryption.Alg.keyGen pw [bits msk, bits C] :
      Call Bits))

/-- The oracle `Challenge` of the game. -/
noncomputable def chBody (isReal : Bool) (x : U.Attr) (mpk : Bits) : Bits → Body :=
  Body.args fun (μ : U.Msg) => Body.log 1 fun own =>
    if own.isEmpty = true then
      if isReal = true then
        Answerable.answer (Call.ofImpl impl PredicateEncryption.Alg.enc pw [bits mpk, bits x, bits μ] :
          Call Bits)
      else Answerable.answer (Call.ofProgram Sim pw [bits mpk] : Call Bits)
    else Body.invalid

/-- The rest of the game after the attribute `x` is received. -/
noncomputable def afterSelect (isReal : Bool) (x : U.Attr) : Prog Unit :=
  Drawable.prog (Call.ofImpl impl PredicateEncryption.Alg.setup pw [] : Call (Bits × Bits)) fun v =>
    match v with
    | (mpk, msk) => Prog.give mpk (Prog.oracle false (keyBody U P impl pw x msk)
        (Prog.oracle false (chBody U impl Sim pw isReal x mpk) (Prog.done ())))

/-- **The game `AttributeHiding Sim isReal`** at one index (`pw` the tuple of the parameters). -/
noncomputable def ahGame (isReal : Bool) : Prog Unit :=
  Prog.recv (afterSelect U P impl Sim pw isReal)

/-- **The requirement `attributeHiding t`** of `PredicateEncryption` over a family of universes,
for implementations without oracles, is `DecisionHard` of `ahGame`. -/
theorem attributeHiding_iff (Univ : ℕ → Universe) (Pred : ∀ κ, FunctionClass (Univ κ).Attr Bool)
    (t₁ t₂ : Size .bound) (impl : ℕ → AImpl) (I : ℕ → OracleImpl (Oracle.join []).ops) :
    (PredicateEncryption (fun κ => (Univ κ).Attr) (fun κ => (Univ κ).Msg) Pred t₁ t₂ []).prop
        PredicateEncryption.Req.attributeHiding (Oracle.join []) impl I ↔
      ∃ Sim : ℕ → Program (Oracle.join []).ops,
        DecisionHard 3 (fun κ => Ext.advCost (Oracle.join []) κ)
          (fun κ => ahGame (Univ κ) (Pred κ) (impl κ) (Sim κ) (pwOf κ)) pwOf
          (fun κ => Ext.of (Oracle.join []) (I κ)) t₂ := Iff.rfl

/-! ### The laws of the algorithms -/

variable {Pk Sk Ct : Type} (encMPK : Pk → Bits) (encMSK : Sk → Bits) (encCT : Ct → Bits)
  (setupW : PMF (Pk × Sk)) (keyW : Pk → P.Desc → PMF Bits) (keyS : Pk × Sk → P.Desc → PMF Bits)
  (encW : Pk → U.Attr → U.Msg → PMF Ct) (simW : Pk → PMF Ct)

/-- **The laws of the algorithms and of the simulator**, on the words of abstract objects:
`setup` outputs the words of `(mpk, msk) ← setupW`; on the secret key word of an output
`v = (mpk, msk)` of `setup` and a predicate `C`, `keyGen` outputs a key word with the law
`keyS v C`, which may read the whole secret (as a sampler run with a trapdoor); on the public key
word of an output of `setup`, `enc` encrypts with the law `encW mpk x μ` and the simulator outputs
a ciphertext with the law `simW mpk`. -/
structure KLaws : Prop where
  setup : impl.run PredicateEncryption.Alg.setup pw [] =
    setupW.map fun v => [encMPK v.1, encMSK v.2]
  keyGen : ∀ v ∈ setupW.support, ∀ C : P.Desc,
    impl.run PredicateEncryption.Alg.keyGen pw [encMSK v.2, bits C] = (keyS v C).map fun sk => [sk]
  enc : ∀ v ∈ setupW.support, ∀ (x : U.Attr) (μ : U.Msg),
    impl.run PredicateEncryption.Alg.enc pw [encMPK v.1, bits x, bits μ] =
      (encW v.1 x μ).map fun ct => [encCT ct]
  sim : ∀ v ∈ setupW.support,
    Sim.run (encodeTuple [pw, encMPK v.1]) = (simW v.1).map fun ct => encodeTuple [encCT ct]

/-! ### The experiment with an abstract secret -/

/-- The key answered to a query word: the law `keyW a C` for the word of a predicate `C`, the
empty word otherwise. The index `a` is what the key law reads: the public key, or the whole
secret. -/
noncomputable def keyOf {Ix : Type} (keyW : Ix → P.Desc → PMF Bits) (a : Ix) (w : Bits) :
    PMF Bits :=
  match (fromBits w : Option P.Desc) with
  | some C => keyW a C
  | none => PMF.pure []

/-- A query word is authorized for `x`: it is the word of a predicate `C` with `C x`. -/
noncomputable def authOf (w : Bits) (x : U.Attr) : Bool :=
  match (fromBits w : Option P.Desc) with
  | some C => P.eval C x
  | none => false

/-- **The challenger with an abstract secret** `(x, mpk, msk)`: the secret is drawn at the
selection of `x`, key queries are answered from `(mpk, msk)` by `keyS`, the challenge is a fresh
draw of `encW mpk x μ` (real) or `simW mpk` (ideal). -/
noncomputable def lazySpecK (isReal : Bool) : Generic.Spec U (U.Attr × Pk × Sk) where
  setup x := setupW.map fun v => (x, v)
  pub σ := encMPK σ.2.1
  key σ := keyOf U P keyS σ.2
  chal σ μ := if isReal then (encW σ.2.1 σ.1 μ).map encCT else (simW σ.2.1).map encCT
  auth := authOf U P

/-- What the game reveals of a run of the experiment: the adversary's guess (its output is
`[true]`, and it selected an attribute or `[true]` encodes one: otherwise the game, which reads
the final output as the attribute, loses) and the flag of a failed `require`. -/
noncomputable def gObs {Sig : Type} (r : Bits × Generic.GState U Sig) : Bool × Bool :=
  (r.1 == [true] && (r.2.attr.isSome || (fromBits [true] : Option U.Attr).isSome), r.2.bad)

/-! ### The states of the game -/

variable (E : Ext)

/-- The context after the selection of `x` with the secret `v`, the logs `K`, `C` of the two game
oracles and the flag `viol`. -/
noncomputable def postCtx (isReal : Bool) (x : U.Attr) (v : Pk × Sk) (K C : List (Bits × Bits))
    (viol : Bool) : Ctx :=
  { oracles := [⟨false, keyBody U P impl pw x (encMSK v.2), true, K⟩,
      ⟨false, chBody U impl Sim pw isReal x (encMPK v.1), true, C⟩],
    violated := viol, ext := E }

/-- The state of the game before the selection. -/
noncomputable def preState (isReal : Bool) : GameState Unit :=
  ⟨Prog.recv (afterSelect U P impl Sim pw isReal), { ext := E }⟩

/-- The states of the game and of the experiment that correspond. -/
def Rel (isReal : Bool) (gs : GameState Unit) (s : Generic.GState U (U.Attr × Pk × Sk)) : Prop :=
  (s = {} ∧ gs = preState U P impl Sim pw E isReal) ∨
    ∃ x v K C, s.attr = some x ∧ s.sec = some (x, v) ∧ v ∈ setupW.support ∧
      s.msg.isNone = C.isEmpty ∧
      gs = ⟨.done (), postCtx U P impl Sim pw encMPK encMSK E isReal x v K C s.bad⟩

/-! ### The steps of the game -/

variable {U P impl Sim pw encMPK encMSK encCT setupW keyW keyS encW simW}

theorem decode_attr (w : Bits) : decode U.encAttr w = (fromBits w : Option U.Attr) := rfl

theorem decode_msg (w : Bits) : decode U.encMsg w = (fromBits w : Option U.Msg) := rfl

theorem decodeOuts_pair (a b : Bits) :
    (Outs.decodeOuts [a, b] : Option (Bits × Bits)) = some (a, b) := by
  show ((fromBits a : Option Bits).bind fun x => (Outs.decodeOuts [b] : Option Bits).map (x, ·)) = _
  simp

/-- The selection of `x`: `setup` runs, the public key is sent, the two oracles open. -/
theorem advance_afterSelect (hL : KLaws U P impl Sim pw encMPK encMSK encCT setupW keyS encW simW)
    (isReal : Bool) (x : U.Attr) :
    Prog.advance (afterSelect U P impl Sim pw isReal x) { ext := E } =
      setupW.map fun v => ([encMPK v.1], .done (),
        postCtx U P impl Sim pw encMPK encMSK E isReal x v [] [] false) := by
  unfold afterSelect
  rw [show (Call.ofImpl impl PredicateEncryption.Alg.setup pw [] : Call (Bits × Bits)) =
    .pure (AlgCall.ofImpl impl PredicateEncryption.Alg.setup pw []) from rfl,
    Prog.drawable_call_pure, Prog.advance_drawable_call]
  show (impl.run PredicateEncryption.Alg.setup pw []).bind _ = _
  rw [hL.setup, PMF.bind_map]
  refine congrArg (PMF.bind setupW) (funext fun v => ?_)
  simp only [Function.comp_apply, decodeOuts_pair, Prog.advance_give, Prog.advance, PMF.pure_map]
  rfl

/-- An oracle answering with an oracle-free call whose outputs are one word with the law of `f a`,
`a ← D`. -/
theorem eval_answer_pure (c : AlgCall Bits) {γ : Type} (D : PMF γ) (f : γ → Bits)
    (h : c.law = D.map fun a => [f a]) (ctx : Ctx) :
    (Answerable.answer (Call.pure c : Call Bits)).eval ctx = D.map fun a => (some (f a), ctx) := by
  show (Body.sample (c.law.map bits) _).eval ctx = _
  rw [Body.eval, h, PMF.map_comp, PMF.bind_map]
  refine congrArg (PMF.bind D) (funext fun a => ?_)
  simp only [Function.comp_apply, HasBits.fromBits_bits, Option.bind_some, Prog.decodeOuts_single,
    Prog.fromBits_word]
  rfl

theorem keyBody_eval_none {x : U.Attr} {msk : Bits} {w : Bits}
    (hw : (fromBits w : Option P.Desc) = none) (ctx : Ctx) :
    (keyBody U P impl pw x msk w).eval ctx = PMF.pure (none, ctx) := by
  simp only [keyBody, Body.args, hw, Body.eval]

theorem keyBody_eval_some (hL : KLaws U P impl Sim pw encMPK encMSK encCT setupW keyS encW simW)
    {v : Pk × Sk} (hv : v ∈ setupW.support) {x : U.Attr} {w : Bits} {C : P.Desc}
    (hw : (fromBits w : Option P.Desc) = some C) (ctx : Ctx) :
    (keyBody U P impl pw x (encMSK v.2) w).eval ctx =
      (keyS v C).map fun sk => (some sk, ctx.check (¬ P.eval C x = true)) := by
  simp only [keyBody, Body.args, hw, Body.eval]
  exact eval_answer_pure _ _ _ (hL.keyGen v hv C) _

theorem chBody_eval_none {isReal : Bool} {x : U.Attr} {mpk : Bits} {w : Bits}
    (hw : (fromBits w : Option U.Msg) = none) (ctx : Ctx) :
    (chBody U impl Sim pw isReal x mpk w).eval ctx = PMF.pure (none, ctx) := by
  simp only [chBody, Body.args, hw, Body.eval]

theorem chBody_eval_used {isReal : Bool} {x : U.Attr} {mpk : Bits} {w : Bits} {μ : U.Msg}
    (hw : (fromBits w : Option U.Msg) = some μ) (ctx : Ctx) (hc : (ctx.logOf 1).isEmpty = false) :
    (chBody U impl Sim pw isReal x mpk w).eval ctx = PMF.pure (none, ctx) := by
  simp only [chBody, Body.args, hw, Body.eval, hc]
  rfl

theorem chBody_eval_fresh (hL : KLaws U P impl Sim pw encMPK encMSK encCT setupW keyS encW simW)
    {v : Pk × Sk} (hv : v ∈ setupW.support) {isReal : Bool} {x : U.Attr} {w : Bits} {μ : U.Msg}
    (hw : (fromBits w : Option U.Msg) = some μ) (ctx : Ctx) (hc : (ctx.logOf 1).isEmpty = true) :
    (chBody U impl Sim pw isReal x (encMPK v.1) w).eval ctx =
      (if isReal then (encW v.1 x μ).map encCT else (simW v.1).map encCT).map
        fun ct => (some ct, ctx) := by
  simp only [chBody, Body.args, hw, Body.eval, hc, ite_true]
  cases isReal
  · simp only [Bool.false_eq_true, ite_false, PMF.map_comp]
    refine eval_answer_pure _ _ (encCT) ?_ ctx
    show (Sim.run (encodeTuple [pw, encMPK v.1])).map (decodeTuple 1) = _
    rw [hL.sim v hv, PMF.map_comp]
    congr 1
    funext ct
    exact decodeTuple_encodeTuple [encCT ct]
  · simp only [ite_true, PMF.map_comp]
    exact eval_answer_pure _ _ encCT (hL.enc v hv x μ) ctx

theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-- Before the selection: the attribute received runs `setup`, other messages are ignored, the
oracles do not exist yet. -/
theorem step_pre (hL : KLaws U P impl Sim pw encMPK encMSK encCT setupW keyS encW simW)
    (hE : E.advOps = 0) (isReal : Bool) (q : Fin 3 × Bits) :
    ∃ upd : Bits × Generic.GState U (U.Attr × Pk × Sk) → GameState Unit,
      handler q (preState U P impl Sim pw E isReal) =
        (Generic.oracle (lazySpecK U P encMPK encCT setupW keyS encW simW isReal) q {}).map
          (fun r => (r.1, upd r)) ∧
      ∀ r ∈ (Generic.oracle (lazySpecK U P encMPK encCT setupW keyS encW simW isReal) q {}).support,
        Rel U P impl Sim pw encMPK encMSK setupW E isReal (upd r) r.2 := by
  obtain ⟨i, w⟩ := q
  rcases fin3_cases i with rfl | rfl | rfl
  · cases hd : (fromBits w : Option U.Attr) with
    | none =>
      refine ⟨fun _ => preState U P impl Sim pw E isReal, ?_, ?_⟩
      · rw [preState, Prog.recv, handler_receive_ignore rfl (by simp [Prog.recvK, hd])]
        simp [Generic.oracle, Generic.oracleWith, selectOp, decode_attr, hd]
      · intro r hr
        simp [Generic.oracle, Generic.oracleWith, selectOp, decode_attr, hd] at hr
        subst hr
        exact .inl ⟨rfl, rfl⟩
    | some x =>
      refine ⟨fun r => match r.2.sec with
        | some σ => ⟨.done (), postCtx U P impl Sim pw encMPK encMSK E isReal x σ.2 [] [] false⟩
        | none => preState U P impl Sim pw E isReal, ?_, ?_⟩
      · rw [preState, Prog.recv, handler_receive rfl (by
          simp only [Prog.recvK, hd]
          intro h
          cases h)]
        simp only [Prog.recvK, hd]
        rw [advance_afterSelect E hL]
        simp only [Generic.oracle, Generic.oracleWith, selectOp, decode_attr, hd, ite_true,
          lazySpecK, PMF.map_comp]
        rfl
      · intro r hr
        simp only [Generic.oracle, Generic.oracleWith, selectOp, decode_attr, hd, ite_true,
          lazySpecK, PMF.map_comp, PMF.mem_support_map_iff, Function.comp_apply] at hr
        obtain ⟨v, hv, rfl⟩ := hr
        exact .inr ⟨x, v, [], [], rfl, rfl, hv, rfl, rfl⟩
  · refine ⟨fun _ => preState U P impl Sim pw E isReal, ?_, ?_⟩
    · rw [handler_of_ne_zero (by simp) hE]
      simp [answerOracle, preState, Generic.oracle, Generic.oracleWith, selectOp, keyGenOp]
    · intro r hr
      simp [Generic.oracle, Generic.oracleWith, selectOp, keyGenOp] at hr
      subst hr
      exact .inl ⟨rfl, rfl⟩
  · refine ⟨fun _ => preState U P impl Sim pw E isReal, ?_, ?_⟩
    · rw [handler_of_ne_zero (by simp) hE]
      simp [answerOracle, preState, Generic.oracle, Generic.oracleWith, selectOp, keyGenOp]
    · intro r hr
      simp [Generic.oracle, Generic.oracleWith, selectOp, keyGenOp] at hr
      subst hr
      exact .inl ⟨rfl, rfl⟩

/-- After the selection: messages are ignored, key queries and the one challenge are answered
from the secret. -/
theorem step_post (hL : KLaws U P impl Sim pw encMPK encMSK encCT setupW keyS encW simW)
    (hE : E.advOps = 0) (isReal : Bool) (x : U.Attr) (v : Pk × Sk) (hv : v ∈ setupW.support)
    (K C : List (Bits × Bits)) (m : Option U.Msg) (bad : Bool) (hm : m.isNone = C.isEmpty)
    (q : Fin 3 × Bits) :
    ∃ upd : Bits × Generic.GState U (U.Attr × Pk × Sk) → GameState Unit,
      handler q (⟨.done (), postCtx U P impl Sim pw encMPK encMSK E isReal x v K C bad⟩ :
          GameState Unit) =
        (Generic.oracle (lazySpecK U P encMPK encCT setupW keyS encW simW isReal) q
          { attr := some x, sec := some (x, v), msg := m, bad := bad }).map
          (fun r => (r.1, upd r)) ∧
      ∀ r ∈ (Generic.oracle (lazySpecK U P encMPK encCT setupW keyS encW simW isReal) q
          { attr := some x, sec := some (x, v), msg := m, bad := bad }).support,
        Rel U P impl Sim pw encMPK encMSK setupW E isReal (upd r) r.2 := by
  obtain ⟨i, w⟩ := q
  rcases fin3_cases i with rfl | rfl | rfl
  · refine ⟨fun _ => ⟨.done (), postCtx U P impl Sim pw encMPK encMSK E isReal x v K C bad⟩,
      ?_, ?_⟩
    · simp [handler, Generic.oracle, Generic.oracleWith, selectOp]
    · intro r hr
      simp [Generic.oracle, Generic.oracleWith, selectOp] at hr
      subst hr
      exact .inr ⟨x, v, K, C, rfl, rfl, hv, hm, rfl⟩
  · cases hd : (fromBits w : Option P.Desc) with
    | none =>
      refine ⟨fun _ => ⟨.done (), postCtx U P impl Sim pw encMPK encMSK E isReal x v K C bad⟩,
        ?_, ?_⟩
      · rw [handler_of_ne_zero (by simp) hE]
        simp [answerOracle, postCtx, keyBody_eval_none hd, Generic.oracle, Generic.oracleWith,
          selectOp, keyGenOp, lazySpecK, keyOf, authOf, hd]
      · intro r hr
        simp [Generic.oracle, Generic.oracleWith, selectOp, keyGenOp, lazySpecK, keyOf, authOf,
          hd] at hr
        subst hr
        exact .inr ⟨x, v, K, C, rfl, rfl, hv, hm, rfl⟩
    | some F =>
      refine ⟨fun r => ⟨.done (), postCtx U P impl Sim pw encMPK encMSK E isReal x v
        (K ++ [(w, r.1)]) C r.2.bad⟩, ?_, ?_⟩
      · rw [handler_of_ne_zero (by simp) hE]
        simp only [answerOracle, postCtx, List.getElem?_cons_zero, Bool.not_true,
          Bool.false_eq_true, ite_false, show ((1 : Fin 3).val - 1) = 0 from rfl]
        rw [keyBody_eval_some hL hv hd]
        simp only [Generic.oracle, Generic.oracleWith, selectOp, keyGenOp, lazySpecK, keyOf, authOf,
          hd, PMF.map_comp]
        simp only [show ((1 : Fin 3) = 0) = False from by decide, ite_false, ite_true,
          PMF.map_comp]
        congr 1
        funext sk
        simp [Ctx.check, Ctx.record]
      · intro r hr
        simp only [Generic.oracle, Generic.oracleWith, selectOp, keyGenOp, lazySpecK, keyOf,
          authOf, hd, show ((1 : Fin 3) = 0) = False from by decide, ite_false, ite_true,
          PMF.mem_support_map_iff] at hr
        obtain ⟨sk, -, rfl⟩ := hr
        exact .inr ⟨x, v, K ++ [(w, sk)], C, rfl, rfl, hv, hm, rfl⟩
  · have hlog : (postCtx U P impl Sim pw encMPK encMSK E isReal x v K C bad).logOf 1 = C := rfl
    have hne : ((2 : Fin 3) = 0) = False := by decide
    have hne' : ((2 : Fin 3) = 1) = False := by decide
    cases hd : (fromBits w : Option U.Msg) with
    | none =>
      refine ⟨fun _ => ⟨.done (), postCtx U P impl Sim pw encMPK encMSK E isReal x v K C bad⟩,
        ?_, ?_⟩
      · rw [handler_of_ne_zero (by simp) hE]
        cases m <;>
        simp [answerOracle, postCtx, chBody_eval_none hd, Generic.oracle, Generic.oracleWith,
          selectOp, keyGenOp, decode_msg, hd]
      · intro r hr
        cases m <;>
        simp [Generic.oracle, Generic.oracleWith, selectOp, keyGenOp, decode_msg, hd] at hr <;>
        subst hr <;>
        exact .inr ⟨x, v, K, C, rfl, rfl, hv, hm, rfl⟩
    | some μ =>
      cases m with
      | some μ₀ =>
        have hc : C.isEmpty = false := by simpa using hm.symm
        refine ⟨fun _ => ⟨.done (), postCtx U P impl Sim pw encMPK encMSK E isReal x v K C bad⟩,
          ?_, ?_⟩
        · rw [handler_of_ne_zero (by simp) hE]
          simp only [answerOracle, show ((2 : Fin 3).val - 1) = 1 from rfl]
          simp only [postCtx, List.getElem?_cons_succ, List.getElem?_cons_zero, Bool.not_true,
            Bool.false_eq_true, ite_false]
          rw [chBody_eval_used hd _ (hlog ▸ hc)]
          simp [Generic.oracle, Generic.oracleWith, selectOp, keyGenOp]
        · intro r hr
          simp [Generic.oracle, Generic.oracleWith, selectOp, keyGenOp] at hr
          subst hr
          exact .inr ⟨x, v, K, C, rfl, rfl, hv, hm, rfl⟩
      | none =>
        have hc : C.isEmpty = true := by simpa using hm.symm
        refine ⟨fun r => ⟨.done (), postCtx U P impl Sim pw encMPK encMSK E isReal x v K
          (C ++ [(w, r.1)]) r.2.bad⟩, ?_, ?_⟩
        · rw [handler_of_ne_zero (by simp) hE]
          simp only [answerOracle, show ((2 : Fin 3).val - 1) = 1 from rfl]
          simp only [postCtx, List.getElem?_cons_succ, List.getElem?_cons_zero, Bool.not_true,
            Bool.false_eq_true, ite_false]
          rw [chBody_eval_fresh hL hv hd _ (hlog ▸ hc)]
          simp only [Generic.oracle, Generic.oracleWith, selectOp, keyGenOp, decode_msg, hd, hne,
            hne', ite_false, lazySpecK, PMF.map_comp]
          congr 1
        · intro r hr
          simp only [Generic.oracle, Generic.oracleWith, selectOp, keyGenOp, decode_msg, hd, hne,
            hne', ite_false, PMF.mem_support_map_iff] at hr
          obtain ⟨ct, -, rfl⟩ := hr
          refine .inr ⟨x, v, K, C ++ [(w, ct)], rfl, rfl, hv, by simp, rfl⟩

theorem step (hL : KLaws U P impl Sim pw encMPK encMSK encCT setupW keyS encW simW)
    (hE : E.advOps = 0) (isReal : Bool) (q : Fin 3 × Bits) (gs : GameState Unit)
    (s : Generic.GState U (U.Attr × Pk × Sk))
    (h : Rel U P impl Sim pw encMPK encMSK setupW E isReal gs s) :
    ∃ upd : Bits × Generic.GState U (U.Attr × Pk × Sk) → GameState Unit,
      handler q gs =
        (Generic.oracle (lazySpecK U P encMPK encCT setupW keyS encW simW isReal) q s).map
          (fun r => (r.1, upd r)) ∧
      ∀ r ∈ (Generic.oracle (lazySpecK U P encMPK encCT setupW keyS encW simW isReal) q s).support,
        Rel U P impl Sim pw encMPK encMSK setupW E isReal (upd r) r.2 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, v, K, C, hx, hσ, hv, hm, rfl⟩
  · exact step_pre E hL hE isReal q
  · rcases s with ⟨attr, sec, msg, bad⟩
    simp only at hx hσ hm ⊢
    subst hx hσ
    exact step_post E hL hE isReal x v hv K C msg bad hm q

/-- The end of the game after the adversary halted before the selection: its output is read as
the attribute. -/
theorem drain_afterSelect (hL : KLaws U P impl Sim pw encMPK encMSK encCT setupW keyS encW simW)
    (isReal : Bool) (x : U.Attr) (o : Bits) :
    Prog.drain (afterSelect U P impl Sim pw isReal x) o { ext := E } =
      setupW.map fun v => (.done (),
        postCtx U P impl Sim pw encMPK encMSK E isReal x v [] [] false) := by
  unfold afterSelect
  rw [show (Call.ofImpl impl PredicateEncryption.Alg.setup pw [] : Call (Bits × Bits)) =
    .pure (AlgCall.ofImpl impl PredicateEncryption.Alg.setup pw []) from rfl,
    Prog.drawable_call_pure, Prog.drain_drawable_call]
  show (impl.run PredicateEncryption.Alg.setup pw []).bind _ = _
  rw [hL.setup, PMF.bind_map]
  refine congrArg (PMF.bind setupW) (funext fun v => ?_)
  simp only [Function.comp_apply, decodeOuts_pair, Prog.drain_give, Prog.drain]
  rfl

/-- The guess and the flag of the game. -/
def obsD (isReal : Bool) (r : Result Unit) : Bool × Bool := (r.guess isReal, r.violated)

theorem finish_eq (hL : KLaws U P impl Sim pw encMPK encMSK encCT setupW keyS encW simW)
    (isReal : Bool) (o : Bits) (gs : GameState Unit) (s : Generic.GState U (U.Attr × Pk × Sk))
    (h : Rel U P impl Sim pw encMPK encMSK setupW E isReal gs s) :
    (finResult (o, gs)).map (obsD isReal) = PMF.pure (gObs U (o, s)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, v, K, C, hx, hσ, hv, hm, rfl⟩
  · simp only [finResult, preState, Prog.recv]
    cases hd : (fromBits o : Option U.Attr) with
    | none =>
      simp only [Prog.recvK, hd, Prog.drain_ignore, PMF.pure_map, obsD, Result.guess,
        Result.violated, gObs]
      congr 1
      by_cases ho : o = [true]
      · subst ho; simp [hd]
      · simp [ho]
    | some x =>
      simp only [Prog.recvK, hd, drain_afterSelect E hL, PMF.map_comp]
      show PMF.map (Function.const _ (o == [true], false)) setupW = _
      rw [PMF.map_const]
      simp only [gObs]
      congr 1
      by_cases ho : o = [true]
      · subst ho; simp [hd]
      · simp [ho]
  · simp only [finResult, PMF.pure_map, obsD, Result.guess, Result.violated, gObs, postCtx, hx]
    simp

/-- **The game is the experiment with an abstract secret**: against every adversary, the guess and
the flag of a failed `require` have the same law. -/
theorem runK_eq (hL : KLaws U P impl Sim pw encMPK encMSK encCT setupW keyS encW simW)
    (hE : E.advOps = 0) (isReal : Bool) (A : Program 3) :
    ((ahGame U P impl Sim pw isReal).run pw A E).map (obsD isReal) =
      (ProbOracleComp.runWith (Generic.oracle (lazySpecK U P encMPK encCT setupW keyS encW simW isReal))
        (A.runOracle pw) {}).map (gObs U) := by
  rw [SigabaNeo.DSL.run_eq, ahGame, Prog.advance_recv, PMF.pure_bind, PMF.map_bind]
  simp only [Prog.instanceWord_singleton]
  unfold Program.runWith
  rw [show ((ProbOracleComp.runWith (Generic.oracle (lazySpecK U P encMPK encCT setupW keyS encW simW
      isReal)) (A.runOracle pw) {}).map (gObs U)) =
      (ProbOracleComp.runWith (Generic.oracle (lazySpecK U P encMPK encCT setupW keyS encW simW
      isReal)) (A.runOracle pw) {}).bind fun r => PMF.pure (gObs U r) from rfl]
  exact runWith_couple _ handler (Rel U P impl Sim pw encMPK encMSK setupW E isReal)
    (step E hL hE isReal) (fun r => (finResult r).map (obsD isReal)) (fun r => PMF.pure (gObs U r))
    (fun o gs s h => finish_eq E hL isReal o gs s h) _ _ _ (.inl ⟨rfl, rfl⟩)

theorem prob_map {α β : Type} (μ : PMF α) (g : α → β) (f : β → Bool) :
    prob (μ.map g) f = prob μ (f ∘ g) := by
  unfold prob
  rw [PMF.toOuterMeasure_map_apply]
  rfl

variable (U P pw encMPK encCT setupW keyS encW simW) in
/-- The run of the experiment against `A`. -/
noncomputable abbrev expRunK (isReal : Bool) (A : Program 3) :
    PMF (Bits × Generic.GState U (U.Attr × Pk × Sk)) :=
  ProbOracleComp.runWith (Generic.oracle (lazySpecK U P encMPK encCT setupW keyS encW simW isReal))
    (A.runOracle pw) {}

/-- **The guess probability of the game** is the probability of the guess in the experiment. -/
theorem guessProbK_eq (hL : KLaws U P impl Sim pw encMPK encMSK encCT setupW keyS encW simW)
    (hE : E.advOps = 0) (isReal : Bool) (A : Program 3) :
    Prog.guessProb (ahGame U P impl Sim pw) pw A isReal E =
      prob (expRunK U P pw encMPK encCT setupW keyS encW simW isReal A) fun r => (gObs U r).1 := by
  unfold Prog.guessProb
  rw [show (Result.guess isReal) = Prod.fst ∘ obsD isReal from rfl, ← prob_map,
    runK_eq E hL hE isReal A, prob_map]
  rfl

/-- **Admissibility**: no `require` of the game fails exactly when the experiment's flag `bad`
stays down. -/
theorem admissibleK_iff (hL : KLaws U P impl Sim pw encMPK encMSK encCT setupW keyS encW simW)
    (hE : E.advOps = 0) (isReal : Bool) (A : Program 3) :
    (ahGame U P impl Sim pw isReal).Admissible pw A E ↔
      ∀ r ∈ (expRunK U P pw encMPK encCT setupW keyS encW simW isReal A).support,
        r.2.bad = false := by
  have h := congrArg PMF.support (runK_eq E hL hE isReal A)
  simp only [PMF.support_map] at h
  constructor
  · intro hA r hr
    have : (gObs U r) ∈ (obsD isReal) '' ((ahGame U P impl Sim pw isReal).run pw A E).support := by
      rw [h]; exact ⟨r, hr, rfl⟩
    obtain ⟨r', hr', he⟩ := this
    have := hA r' hr'
    exact (congrArg Prod.snd he).symm.trans this
  · intro hB r hr
    have : (obsD isReal r) ∈ (gObs U) '' (expRunK U P pw encMPK encCT setupW keyS encW simW
        isReal A).support := by
      rw [← h]; exact ⟨r, hr, rfl⟩
    obtain ⟨r', hr', he⟩ := this
    exact (congrArg Prod.snd he).symm.trans (hB r' hr')

/-! ### Key laws of the public key

The case of a key law that reads the public key only, `keyS v = keyW v.1`: the laws `Laws`, the
challenger `lazySpec` and the statements above for them. -/

section PublicKey

variable (U P impl Sim pw encMPK encMSK encCT setupW keyW encW simW)

/-- **The laws of the algorithms and of the simulator** with a key law of the public key: `KLaws`
where, on the secret key word of an output of `setup` and a predicate `C`, `keyGen` outputs a key
word with the law `keyW mpk C`, which depends on the public key only. -/
structure Laws : Prop where
  setup : impl.run PredicateEncryption.Alg.setup pw [] =
    setupW.map fun v => [encMPK v.1, encMSK v.2]
  keyGen : ∀ v ∈ setupW.support, ∀ C : P.Desc,
    impl.run PredicateEncryption.Alg.keyGen pw [encMSK v.2, bits C] = (keyW v.1 C).map fun sk => [sk]
  enc : ∀ v ∈ setupW.support, ∀ (x : U.Attr) (μ : U.Msg),
    impl.run PredicateEncryption.Alg.enc pw [encMPK v.1, bits x, bits μ] =
      (encW v.1 x μ).map fun ct => [encCT ct]
  sim : ∀ v ∈ setupW.support,
    Sim.run (encodeTuple [pw, encMPK v.1]) = (simW v.1).map fun ct => encodeTuple [encCT ct]

/-- **The challenger with an abstract secret** `(x, mpk, msk)` and a key law of the public key:
the secret is drawn at the selection of `x`, key queries are answered from `mpk`, the challenge is
a fresh draw of `encW mpk x μ` (real) or `simW mpk` (ideal). -/
noncomputable def lazySpec (isReal : Bool) : Generic.Spec U (U.Attr × Pk × Sk) where
  setup x := setupW.map fun v => (x, v)
  pub σ := encMPK σ.2.1
  key σ := keyOf U P keyW σ.2.1
  chal σ μ := if isReal then (encW σ.2.1 σ.1 μ).map encCT else (simW σ.2.1).map encCT
  auth := authOf U P

/-- The challenger of a public key law is the challenger of the law `fun v => keyW v.1` of the
secret. -/
theorem lazySpec_eq (isReal : Bool) :
    lazySpec U P encMPK encCT setupW keyW encW simW isReal =
      lazySpecK U P encMPK encCT setupW (fun v : Pk × Sk => keyW v.1) encW simW isReal := rfl

/-- The run of the experiment against `A`. -/
noncomputable abbrev expRun (isReal : Bool) (A : Program 3) :
    PMF (Bits × Generic.GState U (U.Attr × Pk × Sk)) :=
  ProbOracleComp.runWith (Generic.oracle (lazySpec U P encMPK encCT setupW keyW encW simW isReal))
    (A.runOracle pw) {}

variable {U P impl Sim pw encMPK encMSK encCT setupW keyW encW simW}

/-- The laws with a key law of the public key are the laws with the key law `fun v => keyW v.1`
of the secret. -/
theorem Laws.toK (hL : Laws U P impl Sim pw encMPK encMSK encCT setupW keyW encW simW) :
    KLaws U P impl Sim pw encMPK encMSK encCT setupW (fun v : Pk × Sk => keyW v.1) encW simW :=
  ⟨hL.setup, hL.keyGen, hL.enc, hL.sim⟩

/-- The laws with another key law for the same `setup`, `enc` and simulator. -/
theorem KLaws.withKey {keyS keyS' : Pk × Sk → P.Desc → PMF Bits}
    (hL : KLaws U P impl Sim pw encMPK encMSK encCT setupW keyS encW simW)
    (hk : ∀ v ∈ setupW.support, ∀ C : P.Desc,
      impl.run PredicateEncryption.Alg.keyGen pw [encMSK v.2, bits C] =
        (keyS' v C).map fun sk => [sk]) :
    KLaws U P impl Sim pw encMPK encMSK encCT setupW keyS' encW simW :=
  ⟨hL.setup, hk, hL.enc, hL.sim⟩

/-- **The game is the experiment with an abstract secret**, for a key law of the public key. -/
theorem run_eq (hL : Laws U P impl Sim pw encMPK encMSK encCT setupW keyW encW simW)
    (hE : E.advOps = 0) (isReal : Bool) (A : Program 3) :
    ((ahGame U P impl Sim pw isReal).run pw A E).map (obsD isReal) =
      (expRun U P pw encMPK encCT setupW keyW encW simW isReal A).map (gObs U) :=
  runK_eq E hL.toK hE isReal A

/-- **The guess probability of the game** is the probability of the guess in the experiment. -/
theorem guessProb_eq (hL : Laws U P impl Sim pw encMPK encMSK encCT setupW keyW encW simW)
    (hE : E.advOps = 0) (isReal : Bool) (A : Program 3) :
    Prog.guessProb (ahGame U P impl Sim pw) pw A isReal E =
      prob (expRun U P pw encMPK encCT setupW keyW encW simW isReal A) fun r => (gObs U r).1 :=
  guessProbK_eq E hL.toK hE isReal A

/-- **Admissibility**: no `require` of the game fails exactly when the experiment's flag `bad`
stays down. -/
theorem admissible_iff (hL : Laws U P impl Sim pw encMPK encMSK encCT setupW keyW encW simW)
    (hE : E.advOps = 0) (isReal : Bool) (A : Program 3) :
    (ahGame U P impl Sim pw isReal).Admissible pw A E ↔
      ∀ r ∈ (expRun U P pw encMPK encCT setupW keyW encW simW isReal A).support,
        r.2.bad = false :=
  admissibleK_iff E hL.toK hE isReal A

end PublicKey

end AdvancedCryptography.ExpLUT
