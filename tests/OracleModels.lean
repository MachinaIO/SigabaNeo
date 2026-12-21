import SigabaNeoStd

/-! Exercise the public PrO and ideal-obfuscation declarations through the std import. -/

namespace SigabaNeo.Tests.OracleModels

open SigabaNeo.DSL SigabaNeo.Foundations Filter

variable (L M n m : ℕ → ℕ)
  (F : (κ : ℕ) → FunctionClass (BitVec (L κ)) (BitVec (M κ)))
  (H : StrongPRF.Family n m)
  (δ : {e : ℕ → ℝ // (∀ κ, 0 ≤ e κ) ∧ ∀ d : ℕ, ∀ᶠ κ in atTop, e κ ≤ 1 / (κ : ℝ) ^ d})
  (p t s : Growth)

example (I : ℕ → OracleImpl 0) :
    (StrongPRF n m (growth(2 ^ κ)) []).prop .Pseudorandom Oracle.none H.impl I :=
  H.secure .Pseudorandom I

example : (PseudorandomOracle n m H p).isPublic = ![true, true, false, false] := rfl

-- The distinguishing game has no programming channel. At the target, the ideal
-- evaluation calls the same private Hash used by the simulator.
private noncomputable def hidden (κ : ℕ) (real : Bool) : Prog Unit :=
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
    DecisionHard 3 (fun _ _ ↦ 0) (hidden n m) (fun κ ↦ bits (DSL.unary κ))
      (fun κ ↦ Ext.ofImpl 4 ![true, true, false, false] (I κ)) p :=
  h.2.2

-- Issue a sequence of game queries, threading the actual DSL state between them.
private noncomputable def answers (ctx : Ctx) : List (ℕ × Bits) → PMF (List Bits)
  | [] => PMF.pure []
  | (i, q) :: qs => (ctx.ask i q).bind fun (r, next) ↦
      (answers next qs).map (r :: ·)

private noncomputable def traceQueries (stage : Prog Unit) (qs : List (ℕ × Bits))
    (E : Ext := {}) :=
  (stage.advance { ext := E }).bind fun r ↦ answers r.2.2 qs

-- Test the actual reference branch of Permutation against the machine to which
-- the StrongPRF requirements apply, using the same permutation for both calls.
example (I : ℕ → OracleImpl 4) (h : (PseudorandomOracle n m H p).Holds I) (κ : ℕ)
    (π : Equiv.Perm (BitVec κ)) (k : BitVec κ) (x : BitVec (n κ)) :
    ∃ (enc : HasBits (Equiv.Perm (BitVec κ))) (stage : Bool → Equiv.Perm (BitVec κ) → Prog Unit),
      letI := enc
      let game := fun b ↦ Prog.draw (uniform (Equiv.Perm (BitVec κ))) (stage b)
      AdvLeAll 3 game (bits (DSL.unary κ)) (Ext.ofImpl 4 ![true, true, false, false] (I κ)) 0 ∧
      traceQueries (stage false π) [(0, bits k), (1, bits (π k, x))] =
        ((H.impl κ).run .Eval ((StrongPRFProblem n m).encodeParams κ) [bits k, bits x]).map
          (bits (π k) :: ·) := by
  refine ⟨_, _, h.1 κ, ?_⟩
  rw [H.correct]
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

-- After the handle is sent, 1 and 2 are Eval and P. Test both first-access orders.
example (I : ℕ → OracleImpl 4) (h : (PseudorandomOracle n m H p).Holds I) (κ : ℕ)
    (hd : BitVec κ) (x : BitVec (n κ)) (y z : BitVec (m κ)) :
    ∃ stage : Bool → BitVec κ → Prog Unit,
      let game := fun real ↦ Prog.draw (uniform (BitVec κ)) fun k ↦
        Drawable.prog (Call.oracle 0 (bits k) : Call (BitVec κ)) fun handle ↦
          Prog.give handle (stage real handle)
      AdvLeAll 4 game (bits (DSL.unary κ)) (Ext.ofImpl 4 ![true, true, false, false] (I κ)) 0 ∧
      traceQueries (stage false hd) [(2, bits (x, y)), (2, bits (x, z)), (1, bits (hd, x))] =
        PMF.pure [bits true, bits false, bits y] ∧
      traceQueries (stage false hd) [(1, bits (hd, x)), (2, bits (x, z)), (1, bits (hd, x))] =
        ((uniform (BitVec (m κ))).map fun r ↦ [bits r, bits false, bits r]) ∧
      ∀ other : BitVec κ, other ≠ hd →
        traceQueries (stage true hd)
          [(2, bits (x, y)), (1, bits (hd, x)), (1, bits (other, x))] (probe x y z) =
            PMF.pure [bits true, bits y, bits z] := by
  refine ⟨_, h.2.1 κ, ?_, ?_, ?_⟩
  case refine_3 =>
    intro other hn
    simp [traceQueries, Prog.advance, Prog.var, Prog.readVar, Ctx.varOf, answers, Ctx.ask,
      Body.eval, Body.args, Body.readVar, Body.reply, Drawable.body, Answerable.answer,
      Call.oracle, Call.step, Ctx.step, Ext.query, Outs.decodeOuts, probe, hn,
      PMF.pure_bind, PMF.pure_map]
  all_goals
    simp [traceQueries, Prog.advance, Prog.var, Prog.readVar, Ctx.varOf, Ctx.setVarOf,
      answers, Ctx.ask, Body.eval, Body.args, Body.readVar, Body.assign, Body.reply,
      Drawable.body, Body.draw, Answerable.answer, PMF.bind_map, PMF.pure_bind, PMF.pure_map,
      Function.comp_def]
  rfl

-- The words given to the machines are the public widths in the declared order.
private theorem width_bitvec (b : ℕ) : (⨆ x : BitVec b, (bits x).length) = b := by
  have hw (x : BitVec b) : (bits x).length = b :=
    List.length_ofFn (f := fun i : Fin b ↦ x.getLsbD i)
  simp only [hw, ciSup_const]

example (κ : ℕ) :
    (IdealObfuscationInPrO L M n m F H δ p t s (fun _ ↦ Bits)).encodeParams κ =
      encodeTuple [bits (DSL.unary κ), bits (DSL.unary (L κ)), bits (DSL.unary (M κ)),
        bits (DSL.unary (n κ)), bits (DSL.unary (m κ))] := by
  rw [← width_bitvec (L κ), ← width_bitvec (M κ), ← width_bitvec (n κ), ← width_bitvec (m κ)]
  rfl

-- The program widths and the PrO widths, as well as the two security targets
-- and the simulator budget, can all differ.
example : IdealObfuscationInPrO L M n m F H δ p t s (fun _ ↦ Bits) =
    IdealObfuscation (fun κ ↦ BitVec (L κ)) (fun κ ↦ BitVec (M κ))
      (fun κ ↦ BitVec (n κ)) (fun κ ↦ BitVec (m κ)) (fun _ ↦ Bits) F δ.val t s
      [IdealObfuscation.mediated (PseudorandomOracle n m H p)] := rfl

-- Select a parameterized PrO from outside the module that declared the problem.
sigaba submission InPrO (L M n m : ℕ → ℕ)
    (F : (κ : ℕ) → FunctionClass (BitVec (L κ)) (BitVec (M κ)))
    (H : StrongPRF.Family n m)
    (δ : {e : ℕ → ℝ // (∀ κ, 0 ≤ e κ) ∧ ∀ d : ℕ, ∀ᶠ κ in atTop, e κ ≤ 1 / (κ : ℝ) ^ d})
    (p t s : Growth) (impl : ℕ → Impl IdealObfuscation.sig 4) :
    IdealObfuscationInPrO L M n m F H δ p t s where
  ObfProg := Bits
  implementation := impl
  cost
    Obf := growth(κ ^ 2)
    Eval := growth(κ ^ 2)
  oracles := [IdealObfuscation.mediated (PseudorandomOracle n m H p)]
  Model assumes nothing
  Correct assumes nothing
  IdealSecure assumes nothing

variable (impl : ℕ → Impl IdealObfuscation.sig 4)

-- The game mediates all four channels. Direct calls by honest algorithms retain their
-- declared costs, regardless of the handle, tuple framing or even malformed input.
example : (InPrO L M n m F H δ p t s impl).oracle =
    Oracle.join [IdealObfuscation.mediated (PseudorandomOracle n m H p)] := rfl

example (i : Fin 4) (κ : ℕ) (q : Bits) :
    let O := (InPrO L M n m F H δ p t s impl).oracle
    O.isPublic i = false ∧ O.cost κ (0 : Fin 4) q = 0 ∧
      O.cost κ (1 : Fin 4) q = κ + n κ ∧ O.cost κ (2 : Fin 4) q = κ + n κ ∧
      O.cost κ (3 : Fin 4) q = κ + n κ := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

open IdealObfuscation

-- The simulator reads and writes the same log across calls and stage changes.
-- Both operations forward the complete previous history, including prior writes.
example {a b : ℕ} (x : BitVec a) (y : BitVec b) (E box : Ext) (log : List ExtEntry) :
    (withSimulator (BitVec a) (BitVec b) box (Call.oracle 3 (bits (x, y)) : Call Bool)).run
      E log = (E.answer log (3, bits (x, y))).map fun r ↦
        ([r], log ++ [(3, bits (x, y), r)]) := by
  simp [withSimulator, Call.run, Call.oracle, Ext.query, PMF.map_comp, Function.comp_def]

example {a b : ℕ} (x : BitVec a) (E box : Ext) (log : List ExtEntry) :
    (withSimulator (BitVec a) (BitVec b) box (Call.oracle 2 (bits x) : Call (BitVec b))).run
      E log = (E.answer log (2, bits x)).map fun r ↦
        ([r], log ++ [(2, bits x, r)]) := by
  simp [withSimulator, Call.run, Call.oracle, Ext.query, PMF.map_comp, Function.comp_def]

-- The simulator cannot query the real HEval or smuggle a malformed program
-- request into the log. A black-box query sees only the designated program.
example (E box : Ext) (log : List ExtEntry) (q : Bits) :
    (withSimulator Bits Bits box (Call.oracle 1 q : Call Bits)).run E log =
      PMF.pure ([[]], log) := by
  simp [withSimulator, Call.run, Call.oracle, Ext.query, PMF.pure_map]

example (E box : Ext) (log : List ExtEntry) (q : Bits)
    (bad : (fromBits q : Option (Bits × Bits)) = none) :
    (withSimulator Bits Bits box (Call.oracle 3 q : Call Bool)).run E log =
      PMF.pure ([[]], log) := by
  simp [withSimulator, Call.run, Call.oracle, Ext.query, PMF.pure_map, bad]

example (E box : Ext) (log : List ExtEntry) (q : Bits) :
    (withSimulator Bits Bits box (Call.oracle 0 q : Call Bits)).run E log =
      (box.answer [] (0, q)).map fun r ↦ ([r], log) := by
  simp [withSimulator, Call.run, Call.oracle, Ext.query, PMF.map_comp, Function.comp_def]

end SigabaNeo.Tests.OracleModels
