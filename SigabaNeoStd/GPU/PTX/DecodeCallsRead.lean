import SigabaNeoStd.GPU.PTX.Decode.Finalize
import Lean.Elab.Command

/-! # Checked reading of a body that calls device functions

Lachesis reads a direct call of a module function in place. The loop body of
`Lachesis.Front.readBody` is taken verbatim from its unfolding equation, so the
statements below are about the original decoder and not about a copy. Each
call is joined to a separate equality for the callee's own `readBody`. -/

namespace PtxSym.Calls

open Lean Meta Elab Tactic
open Lachesis Lachesis.Front SigabaNeo.Hardware PtxSym.Normalize

set_option maxHeartbeats 1600000

/-- The loop body of `readBody`, extracted from its unfolding equation. -/
def step : Names → Vars → Callees → ℕ → ℕ → BItem → ReadBodyAcc → DM (ForInStep ReadBodyAcc) := by
  run_tac do
    let some eqs ← getEqnsFor? ``readBody | throwError "readBody has no equation"
    let info ← getConstInfo eqs[0]!
    let v ← forallTelescope info.type fun xs t => do
      let some (_, _, rhs) := t.eq? | throwError "readBody: an equation expected"
      let some e := rhs.find? (·.isAppOfArity ``ForIn.forIn 8) | throwError "readBody: no loop"
      let f := e.appArg!
      for i in [2, 3, 4, 5, 6] do
        if f.containsFVar xs[i]!.fvarId! then throwError "readBody: the loop body reads argument {i}"
      mkLambdaFVars #[xs[0]!, xs[1]!, xs[7]!, xs[8]!, xs[9]!] f
    (← getMainGoal).assign v
    replaceMainGoal []

/-- The part of `readBody` after its loop. -/
def finish (top : ℕ) (acc : ReadBodyAcc) : Body × List ℕ × ℕ × ℕ × List String × Frame :=
  let (frames, _, nb, next, vns, lits, code, labels, tables, keyed, keyedTables) := acc
  let names := labels.map (fun (l, b, _) => (l, b)) ++ tables.map (fun (l, c, _) => (l, c.headD top))
  let keyIn := fun (chain : List ℕ) (l : String) =>
    s!"{l}@{(chain.find? (fun b => names.contains (l, b))).getD top}"
  let resolved := code.map fun ((g, o), chain) => match chain, o with
    | some chain, .bra l => (g, Out.bra (keyIn chain l))
    | some chain, .brx i t => (g, .brx i (keyIn chain t))
    | _, o => (g, o)
  let tbls := tables.map fun (l, c, ls) => (s!"{l}@{c.headD top}", ls.map (keyIn c))
  (⟨resolved, labels.map (fun (l, b, q) => (s!"{l}@{b}", q)) ++ keyed, tbls ++ keyedTables⟩,
   lits.toList, next, nb, vns, frames.headD [])

theorem readBody_eq (E0 : Names) (V : Vars) (frames0 : List Frame) (n : ℕ) (vnames : List String)
    (items : List BItem) (nb0 : ℕ) (C : Callees) (fuel top : ℕ) :
    readBody E0 V frames0 n vnames items nb0 C fuel top =
      (forIn items (frames0, [top], nb0, n, vnames, #[], #[], [], [], [], []) (step E0 V C fuel top)) >>=
        fun acc => pure (finish top acc) := by
  rw [readBody.eq_1]
  rfl

/-- The declarations in scope, the block chain and the counters. -/
abbrev Ctl := List Frame × List ℕ × ℕ × ℕ × List String

/-- What the statements read so far have emitted. -/
abbrev Emit := Array ℕ × Array (Stm × Option (List ℕ)) × List (String × ℕ × ℕ) ×
  List (String × List ℕ × List String) × List (String × ℕ) × List (String × List String)

def pack (k : Ctl) (o : Emit) : ReadBodyAcc := (k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2, o)

def start : Emit := (#[], #[], [], [], [], [])

theorem readBody_run {E0 : Names} {V : Vars} {frames0 : List Frame} {n : ℕ} {vnames : List String}
    {items : List BItem} {nb0 : ℕ} {C : Callees} {fuel top : ℕ} {s s' : DState} {k : Ctl} {o : Emit}
    (hLoop : (forIn items (pack (frames0, [top], nb0, n, vnames) start) (step E0 V C fuel top)).run s =
      .ok (pack k o, s')) :
    (readBody E0 V frames0 n vnames items nb0 C fuel top).run s = .ok (finish top (pack k o), s') := by
  rw [readBody_eq]
  exact stateT_run_bind_ok hLoop rfl

/-! ## Braces and declarations -/

def ctlOne (V : Vars) (it : BItem) (k : Ctl) : DM (Option Ctl) :=
  match it with
  | .open => pure (some ([] :: k.1, k.2.2.1 :: k.2.1, k.2.2.1 + 1, k.2.2.2.1, k.2.2.2.2))
  | .close => pure (some (k.1.drop 1, k.2.1.drop 1, k.2.2.1, k.2.2.2.1, k.2.2.2.2))
  | .decl d => do
    let (bs, next', vns') : Frame × ℕ × List String ←
      if d.space == "reg" then do
        let rs ← liftM (regs d k.2.2.2.1)
        pure (rs, k.2.2.2.1 + rs.length, k.2.2.2.2)
      else if d.space == "param" then do
        let bs ← frameVars d
        pure (bs, k.2.2.2.1, k.2.2.2.2)
      else
        let here := k.2.2.2.2.take d.items.length
        let vns' := k.2.2.2.2.drop d.items.length
        let bs := (d.items.zip here).filterMap fun (i, x) =>
          (V.vars.find? (·.name == x)).map fun v => (i.name, .var v)
        pure (bs, k.2.2.2.1, vns')
    let frame := bs ++ k.1.headD []
    once frame
    pure (some (frame :: k.1.drop 1, k.2.1, k.2.2.1, next', vns'))
  | _ => pure none

def ctls (V : Vars) : List BItem → Ctl → DM (Option Ctl)
  | [], k => pure (some k)
  | it :: is, k => do
    match ← ctlOne V it k with
    | some k' => ctls V is k'
    | none => pure none

theorem ctlOne_sound {E0 : Names} {V : Vars} {C : Callees} {fuel top : ℕ} {it : BItem}
    {k k' : Ctl} (o : Emit) {s s' : DState}
    (h : (ctlOne V it k).run s = .ok (some k', s')) :
    (step E0 V C fuel top it (pack k o)).run s = .ok (.yield (pack k' o), s') := by
  obtain ⟨frames, blocks, nb, next, vns⟩ := k
  obtain ⟨lits, code, labels, tables, keyed, kts⟩ := o
  cases it with
  | «open» =>
    simp only [ctlOne, StateT.run_pure] at h
    cases h
    rfl
  | close =>
    simp only [ctlOne, StateT.run_pure] at h
    cases h
    rfl
  | label l => simp only [ctlOne, StateT.run_pure] at h; cases h
  | targets l ls => simp only [ctlOne, StateT.run_pure] at h; cases h
  | stmt st => simp only [ctlOne, StateT.run_pure] at h; cases h
  | decl d =>
    simp only [ctlOne, ← regs_eq, ← once_fun] at h
    dsimp only [step, pack]
    by_cases h1 : (d.space == "reg") = true
    · simp only [h1, ↓reduceIte, Bind.bind, StateT.bind, Pure.pure, StateT.pure, StateT.run] at h ⊢
      cases hr : (liftM (regNamesOf d next) : DM Frame) s with
      | error e => rw [hr] at h; cases h
      | ok p =>
        rw [hr] at h
        simp only [Except.bind, Except.pure] at h ⊢
        cases ho : (Frame.once (p.1 ++ frames.headD []) : DM Unit) p.2 with
        | error e => rw [ho] at h; cases h
        | ok q =>
          rw [ho] at h
          cases h
          rfl
    · by_cases h2 : (d.space == "param") = true
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bind.bind, StateT.bind, Pure.pure,
          StateT.pure, StateT.run] at h ⊢
        cases hr : (frameVars d : DM Frame) s with
        | error e => rw [hr] at h; cases h
        | ok p =>
          rw [hr] at h
          simp only [Except.bind, Except.pure] at h ⊢
          cases ho : (Frame.once (p.1 ++ frames.headD []) : DM Unit) p.2 with
          | error e => rw [ho] at h; cases h
          | ok q =>
            rw [ho] at h
            cases h
            rfl
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bind.bind, StateT.bind, Pure.pure,
          StateT.pure, StateT.run, Except.bind, Except.pure] at h ⊢
        split at h
        · cases h
        · rename_i q ho
          cases h
          rfl

theorem ctls_sound {E0 : Names} {V : Vars} {C : Callees} {fuel top : ℕ} (is : List BItem)
    {k k' : Ctl} (o : Emit) {s s' : DState}
    (h : (ctls V is k).run s = .ok (some k', s')) :
    (runChunkDM (step E0 V C fuel top) is (pack k o)).run s = .ok (some (pack k' o), s') := by
  induction is generalizing k s with
  | nil =>
    simp only [ctls, StateT.run_pure] at h
    cases h
    rfl
  | cons it is ih =>
    simp only [ctls, StateT.run_bind] at h
    simp only [runChunkDM, StateT.run_bind]
    cases hc : (ctlOne V it k).run s with
    | error e => rw [hc] at h; cases h
    | ok p =>
      obtain ⟨r, s1⟩ := p
      rw [hc] at h
      cases r with
      | none => simp only [Bind.bind, Except.bind, StateT.run_pure] at h; cases h
      | some k1 =>
        rw [ctlOne_sound o hc]
        simp only [Bind.bind, Except.bind] at h ⊢
        exact ih h

/-! ## Statements other than calls -/

/-- The emitted suffix of a checkpoint. -/
structure Chunk where
  lits : Array ℕ := #[]
  code : Array (Stm × Option (List ℕ)) := #[]
  labels : List (String × ℕ × ℕ) := []
  keyed : List (String × ℕ) := []
  keyedTables : List (String × List String) := []

def extend (o : Emit) (c : Chunk) : Emit :=
  (o.1 ++ c.lits, o.2.1 ++ c.code, o.2.2.1 ++ c.labels, o.2.2.2.1, o.2.2.2.2.1 ++ c.keyed,
    o.2.2.2.2.2 ++ c.keyedTables)

def count (o : Emit) : ℕ := o.2.1.size

theorem count_extend (o : Emit) (c : Chunk) : count (extend o c) = count o + c.code.size := by
  simp [count, extend]

theorem count_start : count start = 0 := rfl

/-- The module function a statement calls, as `readBody` selects it. -/
def callee (funcs : List (String × Func)) (st : Stmt) :
    Option (Bool × List Opd × String × List Opd × Func) :=
  (callOf st).bind fun x =>
    match x with
    | (u, rs, f, as) => Option.map (fun x => (u, rs, f, as, x)) (List.lookup f funcs)

def readChunk (E0 : Names) (funcs : List (String × Func)) (trees : List Index)
    (blocks : List ℕ) (top base : ℕ) : List BItem → Chunk → DM (Option Chunk)
  | [], c => pure (some c)
  | .stmt st :: todo, c =>
    match callee funcs st with
    | some _ => pure none
    | none => do
      let (g, o, r) ← decodeStmt { name := resolve trees, sreg := E0.sreg, guarded := E0.guarded } st
      readChunk E0 funcs trees blocks top base todo
        { c with lits := c.lits ++ r.lits, code := c.code.push ((g, o), some blocks) }
  | .label l :: todo, c =>
    readChunk E0 funcs trees blocks top base todo
      { c with labels := c.labels ++ [(l, blocks.headD top, base + c.code.size)] }
  | _ :: _, _ => pure none

private def plain (c : Chunk) : Prop := c.keyed = [] ∧ c.keyedTables = []

private theorem readChunk_sound {E0 : Names} {V : Vars} {C : Callees} {fuel top : ℕ}
    {k : Ctl} {o : Emit} {trees : List Index} {base : ℕ}
    (hn : Indexed k.1 trees) (hpc : count o = base) (is : List BItem) {s s' : DState} {c c' : Chunk}
    (h : (readChunk E0 C.funcs trees k.2.1 top base is c).run s = .ok (some c', s')) :
    (runChunkDM (step E0 V C fuel top) is (pack k (extend o c))).run s =
      .ok (some (pack k (extend o c')), s') := by
  obtain ⟨frames, blocks, nb, next, vns⟩ := k
  obtain ⟨lits, code, labels, tables, keyed, kts⟩ := o
  induction is generalizing s c with
  | nil =>
    simp only [readChunk, StateT.run_pure] at h
    cases h
    rfl
  | cons a is ih =>
    cases a with
    | label l =>
      rw [readChunk] at h
      rw [runChunkDM]
      have done := ih h
      simp only [count] at hpc
      simp only [step, extend, pack, pure_bind, List.append_assoc, Array.size_append, hpc] at done ⊢
      exact done
    | stmt st =>
      have hE : (fun s => frames.findSome? (Frame.named · s)) = resolve trees := funext hn
      rw [readChunk] at h
      rw [runChunkDM]
      cases hc : callee C.funcs st with
      | some x => rw [hc] at h; simp only [StateT.run_pure] at h; cases h
      | none =>
        rw [hc] at h
        simp only [callee] at hc
        simp only [step, pack, extend, hc, read_eq, hE, StateT.run_bind, StateT.run_pure] at h ⊢
        simp only [Bind.bind, Except.bind] at h ⊢
        cases he : (decodeStmt { name := resolve trees, sreg := E0.sreg, guarded := E0.guarded } st).run s with
        | error e => rw [he] at h; cases h
        | ok p =>
          obtain ⟨⟨g, o, r⟩, s1⟩ := p
          rw [he] at h
          simp only [Array.append_assoc, Array.push_append]
          have done := ih h
          simp only [extend, pack] at done
          exact done
    | «open» => simp only [readChunk, StateT.run_pure] at h; cases h
    | close => simp only [readChunk, StateT.run_pure] at h; cases h
    | decl d => simp only [readChunk, StateT.run_pure] at h; cases h
    | targets l ls => simp only [readChunk, StateT.run_pure] at h; cases h

theorem extend_empty (o : Emit) : extend o {} = o := by
  simp [extend]

theorem chunk_sound {E0 : Names} {V : Vars} {C : Callees} {fuel top : ℕ}
    {k : Ctl} {o : Emit} {trees : List Index} {blocks : List ℕ} {base : ℕ}
    (hn : Indexed k.1 trees) (hb : k.2.1 = blocks) (hpc : count o = base) (is : List BItem)
    {s s' : DState} {c : Chunk}
    (h : (readChunk E0 C.funcs trees blocks top base is {}).run s = .ok (some c, s')) :
    (runChunkDM (step E0 V C fuel top) is (pack k o)).run s = .ok (some (pack k (extend o c)), s') := by
  subst hb
  simpa only [extend_empty] using readChunk_sound (V := V) (fuel := fuel) hn hpc is h

/-! ## A call read in place -/

/-- The carry clobber at both boundaries of a taken call. -/
def clobberOf (readsCarry : Bool) : DM (List (Instr Reg)) :=
  if readsCarry then do
    let r ← carryRegister
    pure [Instr.havoc 1 r []]
  else pure []

/-- What an unguarded call emits: the copies in, the body with each return a
branch to the copies out, and the two keys after it. -/
def callChunk (base nb : ℕ) (clobber : List (Instr Reg)) (pre post : List (Reg × Src Reg))
    (b : Body) (ls : List ℕ) : Chunk :=
  let copies := fun (ms : List (Reg × Src Reg)) =>
    (((none : Guard Reg), Out.ins (clobber ++ ms.map fun (d, a) => .alu .mov d [a])), (none : Option (List ℕ)))
  let inner : List (Stm × Option (List ℕ)) :=
    b.code.toList.map fun (g', o) => ((g', match o with | .ret => Out.bra s!"@{nb}" | o => o), none)
  { lits := ls.toArray
    code := (copies pre :: (inner ++ [copies post])).toArray
    keyed := b.labels.map (fun (l, q) => (l, base + 1 + q)) ++
      [(s!"@{nb}", base + 1 + inner.length), (s!"@{nb}+", base + 1 + inner.length + 1)]
    keyedTables := b.tables }

theorem call_sound {E0 : Names} {V : Vars} {C : Callees} {fuel' top : ℕ} {st : Stmt}
    {k : Ctl} {o : Emit} {trees : List Index} {base : ℕ}
    {uni : Bool} {rets args : List Opd} {f : String} {F : Func}
    {s0 s1 s2 s3 : DState} {fr : Frame} {pre post : List (Reg × Src Reg)} {n1 n2 nb' : ℕ}
    {b : Body} {ls : List ℕ} {rest : List String} {fr' : Frame} {clobber : List (Instr Reg)}
    (hn : Indexed k.1 trees) (hpc : count o = base)
    (hcall : callee C.funcs st = some (uni, rets, f, args, F))
    (hin : C.inside.contains f = false)
    (hg : st.guard = none)
    (hframe : (callFrame { name := resolve trees, sreg := E0.sreg, guarded := E0.guarded } F rets args
      k.2.2.2.1).run s0 = .ok ((fr, pre, post, n1), s1))
    (hbody : (readBody E0 V [[], fr, C.module] n1 k.2.2.2.2 F.body (k.2.2.1 + 1)
      { funcs := C.funcs, readsCarry := C.readsCarry, inside := f :: C.inside, module := C.module }
      fuel' k.2.2.1).run s1 = .ok ((b, ls, n2, nb', rest, fr'), s2))
    (hclob : (clobberOf C.readsCarry).run s2 = .ok (clobber, s3)) :
    (runChunkDM (step E0 V C (fuel' + 1) top) [.stmt st] (pack k o)).run s0 =
      .ok (some (pack (k.1, k.2.1, nb', n2, rest)
        (extend o (callChunk base k.2.2.1 clobber pre post b ls))), s3) := by
  obtain ⟨frames, blocks, nb, next, vns⟩ := k
  obtain ⟨lits, code, labels, tables, keyed, kts⟩ := o
  have hE : (fun s => frames.findSome? (Frame.named · s)) = resolve trees := funext hn
  simp only [count] at hpc
  subst hpc
  simp only [callee] at hcall
  simp only [StateT.run] at hframe hbody hclob
  simp only [runChunkDM, step, pack, hcall, hin, hg, hE, Bool.false_eq_true, ↓reduceIte,
    StateT.run_bind, StateT.run_pure]
  simp only [Bind.bind, StateT.run, Pure.pure, Except.bind, Except.pure, hframe, hbody]
  by_cases hrc : C.readsCarry = true
  · simp only [clobberOf, hrc, ↓reduceIte, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
      Except.bind, Except.pure] at hclob ⊢
    cases hcr : carryRegister s2 with
    | error e => rw [hcr] at hclob; cases hclob
    | ok p =>
      rw [hcr] at hclob
      simp only at hclob
      cases hclob
      simp [extend, callChunk, List.append_assoc, Nat.add_assoc, StateT.pure, Pure.pure, Except.pure]
      apply Array.ext'
      simp
      intros; rfl
  · simp only [clobberOf, hrc, Bool.false_eq_true, ↓reduceIte, Pure.pure, StateT.pure,
      Except.pure] at hclob ⊢
    cases hclob
    simp [extend, callChunk, List.append_assoc, Nat.add_assoc, StateT.pure, StateT.bind, Bind.bind,
      Except.bind, Pure.pure, Except.pure]
    apply Array.ext'
    simp
    intros; rfl

/-! ## Names in scope -/

theorem indexed_nil : Indexed [] [] := fun _ => rfl

theorem indexed_cons {t : Index} {frames : List Frame} {trees : List Index}
    (ht : t.check 0 (2^1024) = true) (h : Indexed frames trees) :
    Indexed (t.frame :: frames) (t :: trees) := by
  intro s
  simp only [List.findSome?_cons, Index.named_eq ht, resolve]
  rw [← resolve, ← h s]

/-! ## The emitted code as one list -/

def joined (first : Emit) (chunks : List Chunk) : Emit :=
  ((first.1.toList ++ chunks.flatMap (·.lits.toList)).toArray,
    (first.2.1.toList ++ chunks.flatMap (·.code.toList)).toArray,
    first.2.2.1 ++ chunks.flatMap (·.labels), first.2.2.2.1,
    first.2.2.2.2.1 ++ chunks.flatMap (·.keyed), first.2.2.2.2.2 ++ chunks.flatMap (·.keyedTables))

theorem join_eq {last : Emit} (first : Emit) (chunks : List Chunk)
    (h : last = chunks.foldl extend first) : last = joined first chunks := by
  subst last
  induction chunks generalizing first with
  | nil => simp [joined]
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp [joined, extend, List.append_assoc]

/-- Close a goal with a closed term whose type the kernel finds equal to it. -/
elab "calls_exact " t:term : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  if ty.hasFVar || ty.hasMVar then throwError "expected a closed goal"
  let v ← instantiateMVars (← Term.withSynthesize (Term.elabTerm t none))
  if v.hasFVar || v.hasMVar then throwError "expected a closed term"
  let n ← withOptions (Elab.async.set · false) do mkAuxLemma [] ty v
  g.assign (mkConst n)
  replaceMainGoal []

end PtxSym.Calls
