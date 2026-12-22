import SigabaNeoStd.Foundations.RandomOracle
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# A witness for both properties of the standard random oracle

An `OracleImpl` is given the history of queries and replies. Rebuild the table from
this history, keeping the first value assigned to each key. In the two property
games the same transcript determines both the real oracle's history and the
ideal script's mutable table. The two projections commute with every query, so
even an adaptive strategy has exactly the same output distribution.
-/

namespace SigabaNeo.Foundations.RandomOracle
open SigabaNeo.DSL Cslib

noncomputable section

private abbrev Table (n : ℕ) := Bits ⇀ BitVec n
private abbrev Entry := Fin 2 × Bits × Bits

variable {n : ℕ}

private theorem decodeBits (x : Bits) : (fromBits x : Option Bits) = some x :=
  HasBits.fromBits_bits x

private def insert (t : Table n) (x : Bits) (h : BitVec n) : Table n :=
  if (t.get x).isSome then t else t.set x h

private def replay (t : Table n) (e : Entry) : Table n :=
  if e.1 = 0 then
    match fromBits e.2.2 with
    | some h => insert t e.2.1 h
    | none => t
  else
    match (fromBits e.2.1 : Option (Bits × BitVec n)) with
    | some (x, h) => insert t x h
    | none => t

private def draw (t : Table n) (x : Bits) : PMF (BitVec n) :=
  match t.get x with
  | some h => PMF.pure h
  | none => uniform (BitVec n)

private def atLength (n : ℕ) : OracleImpl 2 := fun log q =>
  let t := log.foldl replay (∅ : Table n)
  if q.1 = 0 then (draw t q.2).map bits
  else match (fromBits q.2 : Option (Bits × BitVec n)) with
    | some (x, _) => PMF.pure (bits (!(t.get x).isSome))
    | none => PMF.pure []

/-- The public operation returns a fresh uniform word on the first lookup.
The private operation sets a fresh key and reports whether it succeeded. -/
def lazySampling (ℓ : ℕ → ℕ) (κ : ℕ) : OracleImpl 2 := atLength (ℓ κ)

/-! ## The property games, with or without the programming operation -/

private def hashBody (ℓ : ℕ → ℕ) (κ : ℕ) (real : Bool) : Bits → Body :=
  Body.args fun (x : Bits) =>
    Body.readVar 0 fun (_ : Table (ℓ κ)) =>
      if real then Answerable.answer (Call.oracle 0 (bits x) : Call (BitVec (ℓ κ)))
      else Body.readVar 0 fun (t : Table (ℓ κ)) =>
        match t.get x with
        | some h => Answerable.answer h
        | none => Drawable.body (uniform (BitVec (ℓ κ))) fun h =>
            Body.readVar 0 fun (t : Table (ℓ κ)) =>
              Body.assign 0 (t.set x h) (Answerable.answer h)

private def programBody (ℓ : ℕ → ℕ) (κ : ℕ) (real : Bool) : Bits → Body :=
  Body.args fun (v : Bits × BitVec (ℓ κ)) =>
    match v with
    | (x,h) =>
      Body.readVar 0 fun (_ : Table (ℓ κ)) =>
        if real then Answerable.answer (Call.oracle 1 (bits (x,h)) : Call Bool)
        else Body.readVar 0 fun (t : Table (ℓ κ)) =>
          if (t.get x).isSome then Answerable.answer false
          else Body.readVar 0 fun (t : Table (ℓ κ)) =>
            Body.assign 0 (t.set x h) (Answerable.answer true)

private def game (ℓ : ℕ → ℕ) (κ : ℕ) (program real : Bool) : Prog Unit :=
  Prog.var (∅ : Table (ℓ κ)) <| Prog.readVar 0 fun (_ : Table (ℓ κ)) =>
    Prog.oracle false (hashBody ℓ κ real) <|
      if program then Prog.readVar 0 fun (_ : Table (ℓ κ)) =>
        Prog.oracle false (programBody ℓ κ real) (.done ())
      else .done ()

private def env (n : ℕ) := Ext.ofImpl 2 ![true, false] (atLength n)

private structure Trace where
  history : List ExtEntry := []
  hashes : List (Bits × Bits) := []
  programs : List (Bits × Bits) := []

private def table (n : ℕ) (s : Trace) : Table n :=
  (s.history.filterMap fun e => if h : e.1 < 2 then some (⟨e.1,h⟩,e.2) else none).foldl replay ∅

private def onHash (s : Trace) (x : Bits) (h : BitVec n) : Trace :=
  { s with history := s.history ++ [(0,x,bits h)], hashes := s.hashes ++ [(x,bits h)] }

private def onProgram (s : Trace) (w x : Bits) (h : BitVec n) (ok : Bool) : Trace :=
  { s with history := s.history ++ [(1,bits (x,h),bits ok)],
           programs := s.programs ++ [(w,bits ok)] }

private theorem table_hash (s : Trace) (x : Bits) (h : BitVec n) :
    table n (onHash s x h) = insert (table n s) x h := by
  simp [table,onHash,List.foldl_append,replay]

private theorem table_program (s : Trace) (w x : Bits) (h : BitVec n) (ok : Bool) :
    table n (onProgram s w x h ok) = insert (table n s) x h := by
  simp [table,onProgram,List.foldl_append,replay]

private def state (ℓ : ℕ → ℕ) (κ : ℕ) (program real : Bool) (s : Trace) : GameState Unit :=
  ⟨.done (), {
    ext := env (ℓ κ)
    extLog := if real then s.history else []
    vars := [bits (if real then ∅ else table (ℓ κ) s)]
    oracles := ⟨false,hashBody ℓ κ real,true,s.hashes⟩ ::
      if program then [⟨false,programBody ℓ κ real,true,s.programs⟩] else [] }⟩

private def hash (n : ℕ) (x : Bits) (s : Trace) : PMF (Bits × Trace) :=
  (draw (table n s) x).map fun h => (bits h, onHash s x h)

private def setKey (n : ℕ) (w : Bits) (s : Trace) : PMF (Bits × Trace) :=
  match (fromBits w : Option (Bits × BitVec n)) with
  | none => PMF.pure ([],s)
  | some (x,h) =>
    let ok := !(table n s x).isSome
    PMF.pure (bits ok, onProgram s w x h ok)

private theorem ext_hash (n : ℕ) (s : Trace) (x : Bits) :
    (env n).query true 0 x s.history =
      ((draw (table n s) x).map bits).map fun a => (a,s.history ++ [(0,x,a)]) := by
  rfl

private theorem ext_program (s : Trace) (x : Bits) (h : BitVec n) :
    (env n).query true 1 (bits (x,h)) s.history =
      let a := bits (!(table n s x).isSome)
      PMF.pure (a, s.history ++ [(1,bits (x,h),a)]) := by
  simp [Ext.query,env,Ext.ofImpl,atLength,table]

private theorem hash_step (ℓ : ℕ → ℕ) (κ : ℕ) (program real : Bool) (x : Bits) (s : Trace) :
    (hash (ℓ κ) x s).map (fun (a,t) => (a,state ℓ κ program real t)) =
      answerOracle 0 x (state ℓ κ program real s) := by
  cases real
  · simp only [hash,PMF.map_comp,Function.comp_def,state,answerOracle,List.getElem?_cons_zero,
      Bool.not_true,Bool.false_eq_true,ite_false,hashBody,Body.args,
      decodeBits,Body.readVar,Body.eval,Ctx.varOf,table_hash]
    cases he : (table (ℓ κ) s).get x <;>
      simp [draw,insert,he,Drawable.body,Body.draw,Body.eval,Body.assign,Answerable.answer,
        Body.reply,Ctx.record,Ctx.varOf,Ctx.setVarOf,PMF.map_bind,Function.comp_def,onHash]
    rfl
  · simp [hash,state,answerOracle,hashBody,Body.args,Body.readVar,Body.eval,Ctx.varOf,
      Answerable.answer,Drawable.body,Call.oracle,Call.step,Ctx.step,ext_hash,Body.reply,
      Ctx.record,onHash,PMF.map_comp,PMF.map_bind,Function.comp_def]
    rfl

private theorem program_step (ℓ : ℕ → ℕ) (κ : ℕ) (real : Bool) (w : Bits) (s : Trace) :
    (setKey (ℓ κ) w s).map (fun (a,t) => (a,state ℓ κ true real t)) =
      answerOracle 1 w (state ℓ κ true real s) := by
  cases hw : (fromBits w : Option (Bits × BitVec (ℓ κ))) with
  | none => simp [setKey,state,answerOracle,programBody,Body.args,hw,Body.eval]
  | some v =>
    obtain ⟨x,h⟩ := v
    cases real
    · simp [setKey,state,answerOracle,programBody,Body.args,hw,Body.eval,Body.readVar,Ctx.varOf,
        table_program]
      cases he : (table (ℓ κ) s).get x <;>
        simp [insert,he,Answerable.answer,Body.assign,Body.reply,Body.eval,
          Ctx.varOf,Ctx.setVarOf,Ctx.record,onProgram]
    · simp [setKey,state,answerOracle,programBody,Body.args,hw,Body.eval,Body.readVar,Ctx.varOf,
        Answerable.answer,Drawable.body,Call.oracle,Call.step,Ctx.step,ext_program,Body.reply,
        Ctx.record,onProgram]

private def channels (program : Bool) := if program then 3 else 2

private def respond (n : ℕ) {program : Bool} (q : Fin (channels program) × Bits) :
    StateT Trace PMF Bits :=
  match q.1.val with
  | 1 => hash n q.2
  | 2 => setKey n q.2
  | _ => fun s => PMF.pure ([],s)

private theorem step (ℓ : ℕ → ℕ) (κ : ℕ) (program real : Bool) (q : Fin (channels program) × Bits) (s : Trace) :
    (respond (ℓ κ) q s).map (fun (a,t) => (a,state ℓ κ program real t)) =
      handler q (state ℓ κ program real s) := by
  obtain ⟨i,x⟩ := q
  cases program
  · change Fin 2 at i
    fin_cases i
    · exact PMF.pure_map ..
    · exact hash_step ℓ κ false real x s
  · change Fin 3 at i
    fin_cases i
    · exact PMF.pure_map ..
    · exact hash_step ℓ κ true real x s
    · exact program_step ℓ κ real x s

private theorem guesses (ℓ : ℕ → ℕ) (κ : ℕ) (program real : Bool) (input : Bits)
    (S : Strategy (channels program)) :
    ((game ℓ κ program real).runStrategy input S (env (ℓ κ))).map (Result.guess real) =
      (ProbOracleComp.runWith (respond (ℓ κ)) (S input) {}).map fun z => z.1 == [true] := by
  have start : (game ℓ κ program real).advance {ext := env (ℓ κ)} =
      PMF.pure ([],.done (), (state ℓ κ program real {}).ctx) := by
    cases program <;> cases real <;>
      simp [game,Prog.advance,Prog.readVar,Prog.var,Ctx.varOf,state,table]
  have run := ProbOracleComp.runWith_map_state _ _ _ (step ℓ κ program real) (S input) {}
  unfold Prog.runStrategy
  rw [start,PMF.pure_bind]
  change ((ProbOracleComp.runWith handler (S input) (state ℓ κ program real {})).bind finish).map _ = _
  rw [← run,PMF.bind_map,PMF.map_bind]
  simp only [Function.comp_def,state,finish,PMF.pure_map,Result.guess,Bool.false_eq_true,ite_false]
  rfl

private theorem property (ℓ : ℕ → ℕ) (κ : ℕ) (program : Bool) (input : Bits) :
    AdvLeAll (channels program) (game ℓ κ program) input (env (ℓ κ)) 0 := by
  intro S _ _
  have same := (guesses ℓ κ program true input S).trans (guesses ℓ κ program false input S).symm
  have view {α : Type} (d : PMF α) (f : α → Bool) : prob d f = prob (d.map f) id := by
    unfold prob
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [advantageS,view,view _ (Result.guess false),same,sub_self,abs_zero]

/-- Both `Random` and `Programmable` hold, for every choice of output lengths. -/
theorem holds_lazySampling (ℓ : ℕ → ℕ) : (RandomOracle ℓ).Holds (lazySampling ℓ) :=
  ⟨fun κ => property ℓ κ false (bits (unary κ)),
   fun κ => property ℓ κ true (bits (unary κ))⟩

end

end SigabaNeo.Foundations.RandomOracle
