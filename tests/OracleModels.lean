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

-- The distinguishing game has no programming channel. At the target, the ideal
-- evaluation calls the same private Hash used by the simulator.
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
  h.2.1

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

-- Issue a sequence of game queries, threading the actual DSL state between them.
private noncomputable def answers (ctx : Ctx) : List (ℕ × Bits) → PMF (List Bits)
  | [] => PMF.pure []
  | (i, q) :: qs => (ctx.ask i q).bind fun (r, next) ↦
      (answers next qs).map (r :: ·)

private noncomputable def traceQueries (stage : Prog Unit) (qs : List (ℕ × Bits))
    (E : Ext := {}) :=
  (stage.advance { ext := E }).bind fun r ↦ answers r.2.2 qs

-- Test the actual reference branch with the same permutation for both calls.
example (I : ℕ → OracleImpl 4) (h : (PseudorandomOracle n m H p).Holds I) (κ : ℕ)
    (π : Equiv.Perm (BitVec κ)) (k : BitVec κ) (x : BitVec (n κ)) :
    ∃ (enc : HasBits (Equiv.Perm (BitVec κ))) (stage : Bool → Equiv.Perm (BitVec κ) → Prog Unit),
      letI := enc
      let game := fun b ↦ Prog.draw (uniform (Equiv.Perm (BitVec κ))) (stage b)
      AdvLeAll 3 game (bits (DSL.unary κ)) (Ext.ofImpl 4 ![true, true, false, false] (I κ)) 0 ∧
      traceQueries (stage false π) [(0, bits k), (1, bits (π k, x))] =
        PMF.pure [bits (π k), bits (H κ k x)] := by
  refine ⟨_, _, h.1 κ, ?_⟩
  simp [traceQueries, Prog.advance, answers, Ctx.ask, Body.eval, Body.args, Body.reply,
    Answerable.answer, PMF.pure_map, PMF.pure_bind]

-- A channel probe for the implementation side. Hash returns y only after
-- Program(x, y) was actually recorded. Ordinary HEval returns z.
private noncomputable def probe {a b : ℕ} (x : BitVec a) (y z : BitVec b) : Ext where
  ops := 4
  answer log q := PMF.pure <| match q.1 with
    | 1 => bits z
    | 2 => if log.head? == some (3, encodeTuple [bits x, bits y], bits true) then bits y else []
    | 3 => bits true
    | _ => []

-- The public oracle sees no private messages in the reference experiment.
private noncomputable def publicOnly {κ b : ℕ} (k hd : BitVec κ) (z : BitVec b) : Ext where
  ops := 4
  answer log q := PMF.pure <| match q.1 with
    | 0 => bits hd
    | 1 => if log == [(0, bits k, bits hd)] then bits z else []
    | _ => []

-- Check first reads, first writes and interleaved calls on the generated game.
-- Even a write of an arbitrary y leaves evaluation at HGen(k) unchanged.
example (I : ℕ → OracleImpl 4) (h : (PseudorandomOracle n m H p).Holds I) (κ : ℕ)
    (k hd : BitVec κ) (x : BitVec (n κ)) (y z : BitVec (m κ)) :
    ∃ g : Bool → Prog Unit,
      AdvLeAll 5 g (bits (DSL.unary κ)) (Ext.ofImpl 4 ![true, true, false, false] (I κ)) 0 ∧
      traceQueries (g false) [(3, bits (x, y)), (3, bits (x, z)), (2, bits x)] =
        PMF.pure [bits true, bits false, bits y] ∧
      traceQueries (g false) [(2, bits x), (3, bits (x, z)), (2, bits x)] =
        ((uniform (BitVec (m κ))).map fun r ↦ [bits r, bits false, bits r]) ∧
      traceQueries (g true) [(3, bits (x, y)), (2, bits x), (1, bits (hd, x))] (probe x y z) =
        PMF.pure [bits true, bits y, bits z] ∧
      traceQueries (g false) [(0, bits k), (3, bits (x, y)), (1, bits (hd, x)), (2, bits x)]
        (publicOnly k hd (H κ k x)) = PMF.pure [bits hd, bits true, bits (H κ k x), bits y] := by
  refine ⟨_, h.2.2 κ, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [traceQueries, Prog.advance, Prog.var, Prog.readVar, Ctx.varOf, Ctx.setVarOf,
      answers, Ctx.ask, Body.eval, Body.args, Body.readVar, Body.assign, Body.reply,
      Drawable.body, Body.draw, Answerable.answer, PMF.bind_map, PMF.pure_bind, PMF.pure_map,
      Call.oracle, Call.step, Ctx.step, Ext.query, Outs.decodeOuts, probe, publicOnly,
      Function.comp_def]
  rfl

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

open IdealObfuscation

-- The simulator reads and writes the same log across calls and stage changes.
-- Both operations forward the complete previous history, including prior writes.
example {a b : ℕ} (x : BitVec a) (y : BitVec b) (E box : Ext) (log : List ExtEntry) :
    (withSimulator (BitVec a) (BitVec b) false box (Call.oracle 3 (bits (x, y)) : Call Bool)).run
      E log = (E.answer log (3, bits (x, y))).map fun r ↦
        ([r], log ++ [(3, bits (x, y), r)]) := by
  simp [withSimulator, Call.run, Call.oracle, Ext.query, PMF.map_comp, Function.comp_def]

example {a b : ℕ} (x : BitVec a) (E box : Ext) (log : List ExtEntry) :
    (withSimulator (BitVec a) (BitVec b) false box (Call.oracle 2 (bits x) : Call (BitVec b))).run
      E log = (E.answer log (2, bits x)).map fun r ↦
        ([r], log ++ [(2, bits x, r)]) := by
  simp [withSimulator, Call.run, Call.oracle, Ext.query, PMF.map_comp, Function.comp_def]

-- The simulator cannot query the real HEval or smuggle a malformed program
-- request into the log. A black-box query sees only the designated program.
example (E box : Ext) (log : List ExtEntry) (q : Bits) :
    (withSimulator Bits Bits false box (Call.oracle 1 q : Call Bits)).run E log =
      PMF.pure ([[]], log) := by
  simp [withSimulator, Call.run, Call.oracle, Ext.query, PMF.pure_map]

example (E box : Ext) (log : List ExtEntry) (q : Bits)
    (bad : (fromBits q : Option (Bits × Bits)) = none) :
    (withSimulator Bits Bits false box (Call.oracle 3 q : Call Bool)).run E log =
      PMF.pure ([[]], log) := by
  simp [withSimulator, Call.run, Call.oracle, Ext.query, PMF.pure_map, bad]

example (E box : Ext) (log : List ExtEntry) (q : Bits) :
    (withSimulator Bits Bits false box (Call.oracle 0 q : Call Bits)).run E log =
      (box.answer [] (0, q)).map fun r ↦ ([r], log) := by
  simp [withSimulator, Call.run, Call.oracle, Ext.query, PMF.map_comp, Function.comp_def]

-- Once exposed, even well-formed requests leave the shared history untouched.
example (E box : Ext) (log : List ExtEntry) (x y : Bits) :
    (withSimulator Bits Bits true box (Call.oracle 3 (bits (x, y)) : Call Bool)).run E log =
      PMF.pure ([bits false], log) ∧
    (withSimulator Bits Bits true box (Call.oracle 2 (bits x) : Call Bits)).run E log =
      PMF.pure ([[]], log) := by
  simp [withSimulator, Call.run, Call.oracle, Ext.query, PMF.pure_map]

private noncomputable def disclosure (stage : Prog Unit) (E : Ext) (log : List ExtEntry)
    (key : Bits) :=
  (stage.advance { ext := E, extLog := log }).bind fun r ↦
    (answerOracle 0 key ⟨r.2.1, r.2.2⟩).map fun reply ↦
      (reply.2.ctx.faulted, reply.2.ctx.violated)

-- The generated game continuation takes only the handle. No inverse is needed.
-- In the ideal branch, submitting the key first restores the public answer.
-- A disclosure after a read or successful write causes a fault, never a disqualification.
example (I : ℕ → OracleImpl 4)
    (hs : (IdealObfuscationInPrO L M n m F H δ p t s ok (fun _ ↦ Bits)).prop .IdealSecure
      (mediated (PseudorandomOracle n m H p) ok) impl I)
    (κ : ℕ) (k hd : BitVec κ) (x : BitVec (n κ)) (y z : BitVec (m κ)) :
    ∃ (input : ℕ → Bits) (stage : (j : ℕ) → Bool → BitVec j → Prog Unit),
      let O := mediated (PseudorandomOracle n m H p) ok
      let g := fun j real ↦ Prog.draw (uniform (BitVec j)) fun key ↦
        Drawable.prog (Call.oracle 0 (bits key) : Call (BitVec j)) (stage j real)
      DecisionHard 8 (fun j ↦ Ext.advCost O j) g input (fun j ↦ Ext.of O (I j)) t ∧
      traceQueries (stage κ false hd) [(0, bits k), (1, bits (hd, x))] (publicOnly k hd z) =
        PMF.pure [bits hd, bits z] ∧
      (let check := fun log ↦ disclosure (stage κ false hd) (publicOnly k hd z)
        ((0, bits k, bits hd) :: log) (bits k)
       check [] = PMF.pure (false, false) ∧
       check [(3, bits (x, y), bits true)] = PMF.pure (true, false) ∧
       check [(2, bits x, bits y)] = PMF.pure (true, false)) := by
  obtain ⟨_, _, _, _, _, _, hard⟩ := hs
  refine ⟨_, _, hard, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [disclosure, answerOracle, Ctx.record, traceQueries, Prog.advance, Prog.var, Prog.readVar,
      Ctx.varOf, Ctx.setVarOf, answers, Ctx.ask, Body.eval, Body.args, Body.readVar, Body.assign,
      Body.reply,
      Drawable.body, Answerable.answer, Call.oracle, Call.step, Ctx.step, Ext.query, Outs.decodeOuts,
      publicOnly, PMF.pure_bind, PMF.pure_map]

end SigabaNeo.Tests.OracleModels
