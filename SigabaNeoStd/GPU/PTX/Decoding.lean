import SigabaNeoStd.GPU.PTX.DecodeHelper

/-! # Decoding nvcc entry points in checked chunks

The body parser, variable layout, register allocation and lowering use Lachesis.
Every intermediate equality is checked before it is composed with the next one. -/

namespace PtxSym

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front

/-- Run a `List` of items through a `DM` `ForIn` body function, returning `none` if `.done` occurs. -/
def runChunkDM {α β : Type} (f : α → β → DM (ForInStep β)) : List α → β → DM (Option β)
  | [], b => pure (some b)
  | x :: xs, b => do
    match ← f x b with
    | .yield b' => runChunkDM f xs b'
    | .done _ => pure none

/-- Base case of `forIn` over `[]` in `DM`. -/
theorem list_forIn_nil_dm {α β : Type} (f : α → β → DM (ForInStep β))
    (b : β) (s : DState) :
    (forIn ([] : List α) b f).run s = .ok (b, s) := rfl

private theorem list_forIn'_append_dm {α β : Type} (f : α → β → DM (ForInStep β))
    (c rest : List α) (b0 b1 b2 : β) (s0 s1 s2 : DState)
    (hc : (runChunkDM f c b0).run s0 = .ok (some b1, s1))
    (hrest : (forIn' rest b1 (fun a _ b => f a b)).run s1 = .ok (b2, s2)) :
    (forIn' (c ++ rest) b0 (fun a _ b => f a b)).run s0 = .ok (b2, s2) := by
  induction c generalizing b0 s0 with
  | nil =>
    simp only [runChunkDM, StateT.run_pure] at hc
    injection hc with hc1
    injection hc1 with hopt hs
    injection hopt with hb
    subst hb; subst hs
    exact hrest
  | cons x xs ih =>
    simp only [runChunkDM, StateT.run_bind] at hc
    cases hfx : (f x b0).run s0 with
    | error e => rw [hfx] at hc; cases hc
    | ok p =>
      rcases p with ⟨step, s'⟩
      rw [hfx] at hc
      cases step with
      | done d =>
        simp only [Bind.bind, Except.bind, StateT.run_pure] at hc
        cases hc
      | yield b' =>
        simp only [Bind.bind, Except.bind] at hc
        change (forIn' (x :: (xs ++ rest)) b0 (fun a _ b => f a b)).run s0 = .ok (b2, s2)
        rw [List.forIn'_cons]
        simp only [StateT.run] at hfx
        simp only [StateT.bind, StateT.run, hfx, Bind.bind, Except.bind]
        exact ih b' s' hc

/-- Split a `List` `forIn` over `c ++ rest` in `DM` using `runChunkDM` on prefix `c`. -/
theorem list_forIn_append_dm {α β : Type} (f : α → β → DM (ForInStep β))
    (c rest : List α) (b0 b1 b2 : β) (s0 s1 s2 : DState)
    (hc : (runChunkDM f c b0).run s0 = .ok (some b1, s1))
    (hrest : (forIn rest b1 f).run s1 = .ok (b2, s2)) :
    (forIn (c ++ rest) b0 f).run s0 = .ok (b2, s2) :=
  list_forIn'_append_dm f c rest b0 b1 b2 s0 s1 s2 hc hrest

/-- Split a `StateT σ (Except ε)` bind into two separate evaluations. -/
theorem stateT_run_bind_ok {σ ε α β : Type} {m : StateT σ (Except ε) α}
    {f : α → StateT σ (Except ε) β} {s0 s1 s2 : σ} {a : α} {b : β}
    (hm : m.run s0 = .ok (a, s1)) (hf : (f a).run s1 = .ok (b, s2)) :
    (m >>= f).run s0 = .ok (b, s2) := by
  simp only [Bind.bind, StateT.bind, StateT.run] at hm hf ⊢
  rw [hm]
  exact hf

/-- Split `bodyOf.go` across a prefix token chunk `c` containing `k` complete body steps. -/
theorem bodyOf_go_chunk {k n : ℕ} {c rest : List Tok} {its is : List BItem} {rem : List Tok}
    (hStep : ∀ (m : ℕ) (r : List Tok) (is' : List BItem) (rem' : List Tok),
      bodyOf.go m 0 r = .ok (is', rem') →
      bodyOf.go (m + k) 0 (c ++ r) = .ok (its ++ is', rem'))
    (hRest : bodyOf.go n 0 rest = .ok (is, rem)) :
    bodyOf.go (n + k) 0 (c ++ rest) = .ok (its ++ is, rem) :=
  hStep n rest is rem hRest

/-- Closing `}` of a body at depth 0 consumes 1 fuel (absorbing any excess `n`). -/
theorem bodyOf_go_close (n : ℕ) :
    bodyOf.go (n + 1) 0 [.punct '}'] = .ok ([], []) := by
  unfold bodyOf.go
  rfl

private theorem span_append_sep (s rest : List Tok)
    (hs : s.all (· != .punct ';') = true) :
    (s ++ .punct ';' :: rest).span (· != .punct ';') = (s, .punct ';' :: rest) := by
  rw [List.span_eq_takeWhile_dropWhile]
  induction s with
  | nil => simp
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp only [List.cons_append, List.takeWhile_cons, List.dropWhile_cons, hs.1, ↓reduceIte]
    have hih := ih hs.2
    injection hih with h1 h2
    rw [h1, h2]

/-- One leading declaration step in a kernel body. -/
theorem bodyOf_go_decl {n : ℕ} {c rest : List Tok} {d : Decl} {w : String}
    {is : List BItem} {rem : List Tok} (hw : w = ".reg" ∨ w = ".shared" ∨ w = ".local")
    (hDecl : ∀ r, declStmt (.word w :: c ++ r) = .ok (d, r))
    (hRest : bodyOf.go n 0 rest = .ok (is, rem)) :
    bodyOf.go (n + 1) 0 (.word w :: c ++ rest) = .ok (.decl d :: is, rem) := by
  have h1 : (w.endsWith ":" && !w.endsWith "::") = false := by rcases hw with rfl | rfl | rfl <;> cbv
  have h2 : (w == ".calltargets" || w == ".callprototype") = false := by rcases hw with rfl | rfl | rfl <;> cbv
  have h3 : w.startsWith "." = true := by rcases hw with rfl | rfl | rfl <;> cbv
  have hD := hDecl rest
  simp only [List.cons_append] at hD ⊢
  rw [bodyOf.go]
  · split
    · rename_i ts' hts'
      rcases hw with rfl | rfl | rfl <;> cbv at hts' <;> cases hts'
    · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
        Pure.pure, Except.pure, hD, hRest]
  · simp
  · intro s r heq
    injection heq with h1
    injection h1 with h2
    rcases hw with rfl | rfl | rfl <;> exact absurd h2 (by decide)

/-- True when token `t` is a valid leading token of a plain instruction statement in `bodyOf.go`. -/
def isStmtHead : Tok → Bool
  | .punct '{' | .punct '}' => false
  | .word w => w != ".pragma" && w != ".loc" && w != ".branchtargets" &&
      !(w.endsWith ":" && !w.endsWith "::") &&
      w != ".calltargets" && w != ".callprototype" && !w.startsWith "."
  | _ => true

/-- Structured token form of a non-decl body item, enabling O(item) parsing without scanning `rest`. -/
inductive SimpleBodyTok where
  | pragma (s : String)
  | label (w : String)
  | stmt (s : List Tok)

/-- Flatten a `SimpleBodyTok` back to raw PTX tokens. -/
def SimpleBodyTok.toks : SimpleBodyTok → List Tok
  | .pragma s => [.word ".pragma", .str s, .punct ';']
  | .label w => [.word w]
  | .stmt s => s ++ [.punct ';']

/-- Parse a single `SimpleBodyTok` independently of any trailing tokens. -/
def SimpleBodyTok.parse : SimpleBodyTok → Option (Option BItem)
  | .pragma _ => some none
  | .label w =>
    if w != ".pragma" && w != ".loc" && w != ".branchtargets" &&
       w.endsWith ":" && !w.endsWith "::" then
      some (some (.label (w.dropEnd 1).toString))
    else none
  | .stmt s =>
    match s with
    | [] => none
    | t :: _ =>
      if isStmtHead t && s.all (· != .punct ';') then
        (Stmt.of s).map (fun st => some (.stmt st))
      else none

/-- Parse a chunk of `SimpleBodyTok`s in O(chunk_size) time without touching `rest`. -/
def parseSimpleBodyChunk : List SimpleBodyTok → Option (List BItem)
  | [] => some []
  | c :: cs => do
    let ob ← c.parse
    let rest ← parseSimpleBodyChunk cs
    pure (match ob with | none => rest | some b => b :: rest)

private theorem no_branchtargets_of_simple {c : SimpleBodyTok} {ob : Option BItem}
    (h : c.parse = some ob) :
    match c.toks with | .word ".branchtargets" :: _ => false | _ => true := by
  cases c with
  | pragma s => rfl
  | label w =>
    simp only [SimpleBodyTok.parse] at h
    by_cases hw : w = ".branchtargets"
    · subst hw; simp at h
    · dsimp only [SimpleBodyTok.toks]
      split
      · rename_i heq; injection heq with heq1; injection heq1 with heq2; exact absurd heq2 hw
      · rfl
  | stmt s =>
    cases s with
    | nil => simp [SimpleBodyTok.parse] at h
    | cons t ts =>
      simp only [SimpleBodyTok.parse] at h
      cases t with
      | punct _ => rfl
      | str _ => rfl
      | word w =>
        by_cases hw : w = ".branchtargets"
        · subst hw; simp [isStmtHead] at h
        · dsimp only [SimpleBodyTok.toks, List.cons_append]
          split
          · rename_i heq; injection heq with heq1; injection heq1 with heq2; exact absurd heq2 hw
          · rfl

private theorem bodyOf_go_simpleTok {n : ℕ} {c : SimpleBodyTok} {rest : List Tok}
    {ob : Option BItem} {is : List BItem} {rem : List Tok}
    (hNoBT : match rest with | .word ".branchtargets" :: _ => false | _ => true)
    (hParse : c.parse = some ob)
    (hRest : bodyOf.go n 0 rest = .ok (is, rem)) :
    bodyOf.go (n + 1) 0 (c.toks ++ rest) =
      .ok (match ob with | none => is | some b => b :: is, rem) := by
  cases c with
  | pragma s =>
    simp only [SimpleBodyTok.parse, Option.some.injEq] at hParse
    subst hParse
    exact hRest
  | label w =>
    simp only [SimpleBodyTok.parse] at hParse
    have hcond : (w != ".pragma" && w != ".loc" && w != ".branchtargets" &&
        w.endsWith ":" && !w.endsWith "::") = true := by
      split at hParse
      · assumption
      · cases hParse
    simp only [hcond, ↓reduceIte, Option.some.injEq] at hParse
    subst hParse
    have hw : w ≠ ".pragma" := by intro he; subst he; simp at hcond
    have hloc : w ≠ ".loc" := by intro he; subst he; simp at hcond
    have hEnd : (w.endsWith ":" && !w.endsWith "::") = true := by
      cases h1 : w.endsWith ":" <;> cases h2 : w.endsWith "::" <;> simp_all
    have hNotP : ∀ (s : String) (r : List Tok),
        .word w :: rest ≠ .word ".pragma" :: .str s :: .punct ';' :: r := by
      intro s r heq; injection heq with hw'; injection hw' with hw''; exact hw hw''
    simp only [SimpleBodyTok.toks, List.singleton_append]
    rw [bodyOf.go]
    · simp only [hEnd, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
      split
      · rename_i ts' hts'
        cbv at hts'
        split at hts'
        · rename_i heq; injection heq with h1; injection h1 with h2; exact absurd h2 hloc
        · cases hts'
      · cases rest with
        | nil => simp only [hRest]
        | cons r0 rs =>
          cases r0 with
          | punct _ => simp only [hRest]
          | str _ => simp only [hRest]
          | word rw0 =>
            by_cases hrw : rw0 = ".branchtargets"
            · subst hrw; simp at hNoBT
            · split
              · rename_i heq; injection heq with h1; injection h1 with h2; exact absurd h2 hrw
              · simp only [hRest]
    · simp
    · intro s r; exact hNotP s r
  | stmt s =>
    cases s with
    | nil => simp [SimpleBodyTok.parse] at hParse
    | cons t ts =>
      simp only [SimpleBodyTok.parse] at hParse
      have hcond : (isStmtHead t && (t :: ts).all (· != .punct ';')) = true := by
        split at hParse
        · assumption
        · cases hParse
      simp only [hcond, ↓reduceIte, Option.map_eq_some_iff] at hParse
      rcases hParse with ⟨st, hSt, rfl⟩
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨hHead, hNoSemi⟩
      have hSpan : ((t :: ts) ++ .punct ';' :: rest).span (· != .punct ';') =
          (t :: ts, .punct ';' :: rest) := span_append_sep (t :: ts) rest hNoSemi
      have hStmtCall : bodyOf.stmt ((t :: ts) ++ .punct ';' :: rest) 0 =
          .ok (.stmt st, 0, rest) := by
        unfold bodyOf.stmt
        rw [hSpan]
        simp only [hSt, Pure.pure, Except.pure]
      simp only [SimpleBodyTok.toks, List.append_assoc, List.singleton_append]
      cases t with
      | punct c =>
        have hc1 : c ≠ '{' := by intro he; subst he; simp [isStmtHead] at hHead
        have hc2 : c ≠ '}' := by intro he; subst he; simp [isStmtHead] at hHead
        rw [bodyOf.go]
        · simp only [List.cons_append] at hStmtCall ⊢
          split
          · rename_i ts' hts'; cbv at hts'; cases hts'
          · split
            · rename_i heq; injection heq with h1; injection h1 with h2; exact absurd h2 hc1
            · rename_i heq; injection heq with h1; injection h1 with h2; exact absurd h2 hc2
            · rename_i heq; cases heq
            · simp only [hStmtCall, Bind.bind, Except.bind, Pure.pure, Except.pure, hRest]
        · simp
        · intro s' r' heq; cases heq
      | str s' =>
        rw [bodyOf.go]
        · simp only [List.cons_append] at hStmtCall ⊢
          split
          · rename_i ts' hts'; cbv at hts'; cases hts'
          · simp only [hStmtCall, Bind.bind, Except.bind, Pure.pure, Except.pure, hRest]
        · simp
        · intro s'' r' heq; cases heq
      | word w =>
        have hw1 : w ≠ ".pragma" := by intro he; subst he; simp [isStmtHead] at hHead
        have hw2 : w ≠ ".loc" := by intro he; subst he; simp [isStmtHead] at hHead
        have hw3 : (w.endsWith ":" && !w.endsWith "::") = false := by
          simp only [isStmtHead] at hHead
          cases h1 : (w.endsWith ":" && !w.endsWith "::") <;> simp_all
        have hw4 : (w == ".calltargets" || w == ".callprototype") = false := by
          simp only [isStmtHead] at hHead
          cases h1 : (w == ".calltargets") <;> cases h2 : (w == ".callprototype") <;> simp_all
        have hw5 : w.startsWith "." = false := by
          simp only [isStmtHead] at hHead
          cases h1 : w.startsWith "." <;> simp_all
        rw [bodyOf.go]
        · simp only [List.cons_append] at hStmtCall ⊢
          split
          · rename_i ts' hts'
            cbv at hts'
            split at hts'
            · rename_i heq; injection heq with h1; injection h1 with h2; exact absurd h2 hw2
            · cases hts'
          · simp only [hw3, hw4, hw5, Bool.false_eq_true, ↓reduceIte,
              hStmtCall, Bind.bind, Except.bind, Pure.pure, Except.pure, hRest]
        · simp
        · intro s' r' heq; injection heq with hw'; injection hw' with hw''; exact hw1 hw''

/-- Parse an entire chunk of `SimpleBodyTok`s in O(chunk_size) time! -/
theorem bodyOf_go_parseSimple {n : ℕ} {chunks : List SimpleBodyTok} {rest : List Tok}
    {its is : List BItem} {rem : List Tok}
    (hNoBT : match rest with | .word ".branchtargets" :: _ => false | _ => true)
    (hParse : parseSimpleBodyChunk chunks = some its)
    (hRest : bodyOf.go n 0 rest = .ok (is, rem)) :
    bodyOf.go (n + chunks.length) 0 (chunks.flatMap SimpleBodyTok.toks ++ rest) =
      .ok (its ++ is, rem) := by
  induction chunks generalizing its with
  | nil =>
    simp only [parseSimpleBodyChunk, Option.some.injEq] at hParse
    subst hParse
    simpa using hRest
  | cons c cs ih =>
    simp only [parseSimpleBodyChunk, Bind.bind, Option.bind, Pure.pure] at hParse
    cases hc : c.parse with
    | none => rw [hc] at hParse; cases hParse
    | some ob =>
      rw [hc] at hParse
      cases hcs : parseSimpleBodyChunk cs with
      | none => rw [hcs] at hParse; cases hParse
      | some its' =>
        rw [hcs] at hParse
        injection hParse with hits
        subst hits
        have hNoBT' : match cs.flatMap SimpleBodyTok.toks ++ rest with
            | .word ".branchtargets" :: _ => false | _ => true := by
          cases cs with
          | nil => simpa using hNoBT
          | cons c2 cs2 =>
            simp only [parseSimpleBodyChunk, Bind.bind, Option.bind] at hcs
            cases hc2 : c2.parse with
            | none => rw [hc2] at hcs; cases hcs
            | some ob2 =>
              have h2 := no_branchtargets_of_simple hc2
              cases ht : c2.toks with
              | nil => cases c2 with | pragma _ => simp [SimpleBodyTok.toks] at ht | label _ => simp [SimpleBodyTok.toks] at ht | stmt s => simp [SimpleBodyTok.toks] at ht
              | cons t2 ts2 =>
                rw [ht] at h2
                simp only [List.flatMap_cons, ht, List.cons_append]
                cases t2 with
                | punct _ => trivial
                | str _ => trivial
                | word w2 =>
                  by_cases hw2 : w2 = ".branchtargets"
                  · subst hw2; simp at h2
                  · split
                    · rename_i heq; injection heq with h1; injection h1 with h2'; exact absurd h2' hw2
                    · trivial
        have hTail := ih hcs
        have hStep := bodyOf_go_simpleTok hNoBT' hc hTail
        simp only [List.length_cons, List.flatMap_cons, List.append_assoc]
        have hAdd : n + (cs.length + 1) = (n + cs.length) + 1 := by omega
        rw [hAdd, hStep]
        cases ob <;> rfl

/-- The module-level shared byte array is either dynamic or declared
inside a device function that has been inlined. Both forms use nine tokens. -/
def sharedPrefix : String × Option ℕ → List Tok
  | (name, none) =>
    [.word ".extern", .word ".shared", .word ".align", .word "16", .word ".b8",
     .word name, .punct '[', .punct ']', .punct ';']
  | (name, some size) =>
    [.word ".shared", .word ".align", .word "16", .word ".b8",
     .word name, .punct '[', .word (toString size), .punct ']', .punct ';']

def modulePrefix (d : Option ((String × Option ℕ) × Decl)) : List Tok :=
  d.toList.flatMap (fun p => sharedPrefix p.1)

def entryTops (d : Option Decl) (nm : String) (ps : List Decl) (body : List BItem)
    (dirs : List PTX.EntryDir) : List Top :=
  .addressSize 64 :: (d.toList.map Top.decl ++ [.entry nm ps dirs body])

/-- Factor the body out of the entry and its optional shared declaration. -/
theorem topsOf_entry_of_body {nm : String} {paramToks bodyToks : List Tok} {ps : List Decl}
    {body : List BItem} {md : Option ((String × Option ℕ) × Decl)}
    {dirs : List PTX.EntryDir} {dirToks : List Tok}
    (hDecl : ∀ p ∈ md, ∀ r, declStmt (sharedPrefix p.1 ++ r) = .ok (p.2, r))
    (hParams : paramsOf (paramToks ++ .punct '{' :: bodyToks) = .ok (ps, dirToks ++ .punct '{' :: bodyToks))
    (hDirs : ∀ r, dirsOf (dirToks ++ .punct '{' :: r) = .ok (dirs, .punct '{' :: r))
    (hBody : bodyOf bodyToks = .ok (body, [])) :
    topsOf (.word ".address_size" :: .word "64" :: (modulePrefix md ++
      .word ".visible" :: .word ".entry" :: .word nm :: .punct '(' ::
      (paramToks ++ .punct '{' :: bodyToks))) =
      .ok (entryTops (md.map Prod.snd) nm ps body dirs) := by
  unfold topsOf
  have h1 : ∀ (k : ℕ) (r : List Tok) (rest : List Top),
      topsOf.go k r = .ok rest →
      topsOf.go (k + 1) (.word ".address_size" :: .word "64" :: r) =
        .ok (.addressSize 64 :: rest) := by
    intro k r rest hR
    have h64 : natOf "64" = .ok 64 := rfl
    have hd : debugDir (.word ".address_size" :: .word "64" :: r) = none := by cbv
    rw [topsOf.go]
    · simp only [hd, h64, hR, Bind.bind, Except.bind, Pure.pure, Except.pure, List.singleton_append]
    · simp
    · intro _ _ h; simp at h
    · intro _ h; simp at h
  have h2 : ∀ (k : ℕ) (r : List Tok) (e : Top),
      topsOf.entry (.word nm :: .punct '(' :: r) = .ok (e, []) →
      topsOf.go (k + 1) (.word ".visible" :: .word ".entry" :: .word nm :: .punct '(' :: r) =
        .ok [e] := by
    intro k r e hE
    have hd : debugDir (.word ".visible" :: .word ".entry" :: .word nm :: .punct '(' :: r) = none := by cbv
    rw [topsOf.go]
    · simp only [hd, hE, Bind.bind, Except.bind, Pure.pure, Except.pure, List.singleton_append]
      cases k <;> rfl
    · simp
    · intro _ _ h; simp at h
    · intro _ h; simp at h
  have hEnt : topsOf.entry (.word nm :: .punct '(' :: (paramToks ++ .punct '{' :: bodyToks)) =
      .ok (.entry nm ps dirs body, []) := by
    unfold topsOf.entry
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hParams, hDirs, hBody]
  have h3 : ∀ (p : (String × Option ℕ) × Decl) (k : ℕ) (r : List Tok) (rest : List Top),
      declStmt (sharedPrefix p.1 ++ r) = .ok (p.2, r) →
      topsOf.go k r = .ok rest →
      topsOf.go (k + 1) (sharedPrefix p.1 ++ r) = .ok (.decl p.2 :: rest) := by
    intro p k r rest hd hR
    have cut : topsOf.go (k+1) (sharedPrefix p.1 ++ r) =
        Except.bind (declStmt (sharedPrefix p.1 ++ r)) (fun z =>
          Except.bind (topsOf.go k z.2) (fun v => Except.ok (Top.decl z.1 :: v))) := by
      have hDebug : debugDir (sharedPrefix p.1 ++ r) = none := by
        rcases p with ⟨⟨name, _|size⟩,d⟩ <;> cbv
      rcases p with ⟨⟨name, _|size⟩,d⟩
      all_goals
        simp only [sharedPrefix, List.cons_append, List.nil_append] at hDebug ⊢
        rw [topsOf.go]
        · simp only [hDebug, Bind.bind, Except.bind, Pure.pure, Except.pure, List.singleton_append]
          rfl
        · simp
        · intro _ _ h; simp at h
        · intro _ h; simp at h
    rw [cut,hd]
    simp only [Except.bind,hR]
  rw [List.length_cons]
  apply h1
  cases md with
  | none =>
    change topsOf.go (_ + 1) (.word ".visible" :: _) = _
    exact h2 _ _ _ hEnt
  | some p =>
    have h := hDecl p rfl
    let r := Tok.word ".visible" :: .word ".entry" :: .word nm :: .punct '(' ::
      (paramToks ++ .punct '{' :: bodyToks)
    have he : modulePrefix (some p) = sharedPrefix p.1 := by simp [modulePrefix]
    rw [he, List.length_cons, List.length_append]
    have hl : (sharedPrefix p.1).length = 9 := by rcases p with ⟨⟨_,_|_⟩,_⟩ <;> rfl
    rw [hl, Nat.add_comm 9]
    exact h3 p _ r _ (h _) (h2 _ _ _ hEnt)

/-- The initial state used by the front end for special registers of a launched grid. -/
def gridRegs (used : List PTX.SReg) : DState := {regs := (List.range used.length).map some}

def gridSlot (used : List PTX.SReg) (s : String) : Option Reg :=
  used.findIdx? (fun r => r.print == s)

/-- The same proof covers an entry without shared objects, one static or dynamic shared
array and any additional statically allocated objects in the body. -/
theorem decodeKernelText_of_steps
    {text ver nm : String} {ts ts1 : List Tok} {ps locals : List Decl} {body : List BItem}
    {texts : Array String} {decls : List PTX.VarDecl} {named : List ℕ} {d : Option Decl}
    {layout} {V : Vars} {frames : List Frame} {modFrame : Frame} {localNames : List String}
    {b : Body} {lits : List ℕ} {nx nb : ℕ} {vns' : List String} {fr : Frame} {st : DState}
    {instrs : List (Guard Reg × Instr Reg)} {labelsOut} {used : List PTX.SReg}
    {ext : Option String} {base : ℕ} {dirs : List PTX.EntryDir}
    (bounds : dirs = [] ∨ dirs = [.maxntid (256,1,1)])
    (hLex : lex text = some (.word ".version" :: .word ver :: .word ".target" :: ts))
    (hTargets : targetsOf ts = .ok ts1)
    (hTops : topsOf ts1 = .ok (entryTops d nm ps body dirs))
    (hBodyVars : bodyVars body = locals)
    (hParam : d.toList.any (·.space == "param") = false)
    (hNoReg : d.toList.any (·.space == "reg") = false)
    (hOnce : onceEach (m := Except String)
        ([nm] ++ d.toList.flatMap fun d => d.items.map (·.name)) (fun x =>
        s!"not covered: {x} declared more than once in the module, the model reads one declaration per name (S:49837-49840)") = Except.ok ())
    (hNoExtern : (d.toList ++ ps ++ body.filterMap fun | .decl d => some d | _ => none).find?
      (fun d => d.linkage == some "extern" && d.space != "shared") = none)
    (hMod : d.toList.filter (·.space != "const") = d.toList)
    (hBase : (d.toList.map (·.items.length)).sum = base)
    (hReg : registerPool dirs (dirs.findSome? fun
        | .reqntid e | .maxntid e => some (PTX.vol e) | _ => none) (body.filterMap fun | .stmt s => some s | _ => none) = .ok ())
    (hGroup : kernelGroup (body.filterMap fun | .stmt s => some s | _ => none) = .ok false)
    (hPeers : needsPeers (body.filterMap fun | .stmt s => some s | _ => none) = false)
    (hVars : varsOf (d.toList ++ ps ++ locals) = .ok (texts, decls))
    (hNamed : namedOf texts decls [nm] body = .ok named)
    (hExt : (decls.flatMap fun d =>
      if d.linkage == .extern then d.items.filter (named.contains ·.varId) else []).head?.map
        (fun i => (apart texts).getD i.varId "") = ext)
    (hLayout : PTX.buildLayout (decls.drop d.toList.length ++ decls.take d.toList.length) named = .ok layout)
    (hV : Vars.of (apart texts) layout = .ok V)
    (hUsed : launchedUsedOf body = used)
    (hModFrame : frameOf V texts (apart texts) (List.range base) = modFrame)
    (hFrames : [[], frameOf V texts (apart texts) (List.range' base ps.length), modFrame] = frames)
    (hDrop : (apart texts).toList.drop (base + ps.length) = localNames)
    (hRead : (readBody { name := fun _ => none, sreg := gridSlot used } V frames
        (gridRegs used).regs.length localNames body 1 { funcs := [], module := modFrame } 0).run
        (gridRegs used) = .ok ((b, lits, nx, nb, vns', fr), st))
    (hCode : codeOf [b] = .ok (instrs, labelsOut)) :
    decodeKernelText text (some nm) = .ok {
      body := instrs, sregs := used, V := V, ext := ext,
      dirs := dirs, peers := false, paired := false, warned := st.warned
    } := by
  have hAddr : (entryTops d nm ps body dirs).filterMap (fun
      | .addressSize n => some n | _ => none) = [64] := by cases d <;> rfl
  have hEntry : (entryTops d nm ps body dirs).filterMap (fun
      | .entry n p ds b => if (some nm).all (· == n) then some (n,p,ds,b) else none
      | _ => none) = [(nm,ps,dirs,body)] := by cases d <;> simp [entryTops]
  have hFns : (entryTops d nm ps body dirs).filterMap (fun
      | .func n f => some (n,f) | _ => none) = [] := by cases d <;> rfl
  have hDecls : (entryTops d nm ps body dirs).filterMap (fun
      | .decl e => some e | _ => none) = d.toList := by cases d <;> rfl
  have hDir : PTX.checkEntryDirectives dirs = .ok () := by rcases bounds with rfl|rfl <;> rfl
  have noCl : (dirs.findSome? fun | .reqnctapercluster e => some e | _ => none) = none := by
    rcases bounds with rfl|rfl <;> rfl
  have noReq : (dirs.findSome? fun | .reqntid e => some e | _ => none) = none := by
    rcases bounds with rfl|rfl <;> rfl
  have hOnce0 : onceEach (m := Except String) ([] : List String) (fun x =>
    s!"not covered: .func {x} defined twice") = Except.ok () := rfl
  have hReach : reachable [] body = [] := rfl
  have hCheckClu : checkCluster false (1, 1, 1) = .ok () := rfl
  have hCheckLD : (PTX.checkLaunchDirectives dirs
      { grid := (1, 1, 1), block := (1, 1, 1),
        cluster := some (1, 1, 1) }).mapError
      (s!"refused: a kernel whose directives admit no launch, its least failing: {·}") = Except.ok (1, 1, 1) := by
    rcases bounds with rfl|rfl <;> decide
  let vd : Except String Unit := do
    onceEach (m := Except String)
      ((some nm).toList ++ d.toList.flatMap fun e => e.items.map (·.name))
      fun x => s!"not covered: {x} declared more than once in the module, the model reads one declaration per name (S:49837-49840)"
    let bodyDecls := body.filterMap fun | BItem.decl d => some d | _ => none
    if let some e := (d.toList ++ ps ++ bodyDecls).find?
        (fun e => e.linkage == some "extern" && e.space != "shared") then
      throw s!"not covered: .extern .{e.space} {", ".intercalate (e.items.map (·.name))}, external linkage (S:49837-49840, S:49852)"
  have hCheckVD : vd = Except.ok () := by
    simp only [vd, Option.toList_some, Bind.bind, Except.bind, hOnce]
    erw [hNoExtern]
    rfl
  have hBV0 : bodyVars [] = [] := rfl
  unfold decodeKernelText
  rw [hLex]
  dsimp only
  simp only [Bind.bind, Except.bind, hTargets, hTops]
  erw [hAddr, hEntry]
  simp only [Pure.pure, Except.pure, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hDir]
  erw [hFns]
  simp only [List.map_nil, hOnce0, hReach, List.flatMap_nil, List.append_nil, hBV0,
    List.any_nil, List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  erw [hReg]; dsimp only
  erw [hGroup]; dsimp only
  erw [hPeers, noCl, noReq]
  simp only [Option.getD_none]
  simp only [Bool.false_eq_true, ↓reduceIte, hCheckClu, hCheckLD]
  erw [hDecls]
  simp only [hParam, hNoReg, Bool.false_eq_true, ↓reduceIte, hMod, hBase, List.length_nil,
    inlineVars, hBodyVars,
    hVars, hNamed, hLayout, hV, hUsed, hDrop, hModFrame, hFrames, hExt]
  have hResult :
      (Except.bind vd fun _ =>
        Except.bind
          (StateT.run
            (readBody { name := fun _ => none, sreg := gridSlot used } V
              frames (gridRegs used).regs.length localNames body 1 { module := modFrame })
            (gridRegs used)) fun v =>
          Except.bind (codeOf [v.1.1]) fun v_1 =>
            Except.ok (KDecoded.mk v_1.1 used V ext dirs false false v.2.warned)) =
      Except.ok
        { body := instrs, sregs := used, V := V, ext := ext, dirs := dirs, peers := false,
          paired := false, warned := st.warned } := by
    rw [hCheckVD]; dsimp only [Except.bind]
    erw [hRead]; dsimp only [Except.bind]
    rw [hCode]
  exact hResult

/-- Accumulator type of `Lachesis.Front.readBody`'s `forIn` loop. -/
abbrev ReadBodyAcc :=
  List Frame × List ℕ × ℕ × ℕ × List String × Array ℕ ×
  Array (Stm × Option (List ℕ)) × List (String × ℕ × ℕ) ×
  List (String × List ℕ × List String) × List (String × ℕ) ×
  List (String × List String)

/-- Simplified `ForIn` body matching `readBody` when `C.funcs = []` and `top = 0`. -/
def readBodySimpleStep (used : List PTX.SReg) (V : Vars) (it : BItem) (acc : ReadBodyAcc) : DM (ForInStep ReadBodyAcc) :=
  let (frames, blocks, nb, next, vns, lits, code, labels, tables, keyed, keyedTables) := acc
  match it with
  | .open =>
    pure (.yield ([] :: frames, nb :: blocks, nb + 1, next, vns, lits, code, labels, tables, keyed, keyedTables))
  | .close =>
    pure (.yield (frames.drop 1, blocks.drop 1, nb, next, vns, lits, code, labels, tables, keyed, keyedTables))
  | .decl d => do
    let (bs, next', vns') : Frame × ℕ × List String ←
      if d.space == "reg" then do
        let rs ← regNamesOf d next
        pure (rs, next + rs.length, vns)
      else if d.space == "param" then do
        let bs ← frameVars d
        pure (bs, next, vns)
      else
        let here := vns.take d.items.length
        let vns' := vns.drop d.items.length
        let bs := (d.items.zip here).filterMap fun (i, x) =>
          (V.vars.find? (·.name == x)).map fun v => (i.name, .var v)
        pure (bs, next, vns')
    let frame := bs ++ frames.headD []
    Frame.once frame
    pure (.yield (frame :: frames.drop 1, blocks, nb, next', vns', lits, code, labels, tables, keyed, keyedTables))
  | .label l =>
    pure (.yield (frames, blocks, nb, next, vns, lits, code, labels ++ [(l, blocks.headD 0, code.size)], tables, keyed, keyedTables))
  | .targets l ls =>
    pure (.yield (frames, blocks, nb, next, vns, lits, code, labels, tables ++ [(l, blocks, ls)], keyed, keyedTables))
  | .stmt st => do
    let E : Names := { name := fun s => frames.findSome? (Frame.named · s), sreg := gridSlot used }
    let (g, o, r) ← readStmt table E st
    pure (.yield (frames, blocks, nb, next, vns, lits ++ r.lits, code.push ((g, o), some blocks), labels, tables, keyed, keyedTables))

/-- Finalization step of `readBody` (when `top = 0`) after its `forIn` loop finishes. -/
def readBodyFinalize (acc : ReadBodyAcc) : Body × List ℕ × ℕ × ℕ × List String × Frame :=
  let (frames, _, nb, next, vns, lits, code, labels, tables, keyed, keyedTables) := acc
  let names := labels.map (fun (l, b, _) => (l, b)) ++ tables.map (fun (l, c, _) => (l, c.headD 0))
  let keyIn := fun (chain : List ℕ) (l : String) =>
    s!"{l}@{(chain.find? (fun b => names.contains (l, b))).getD 0}"
  let resolved := code.map fun ((g, o), chain) => match chain, o with
    | some chain, .bra l => (g, Out.bra (keyIn chain l))
    | some chain, .brx i t => (g, .brx i (keyIn chain t))
    | _, o => (g, o)
  let tbls := tables.map fun (l, c, ls) => (s!"{l}@{c.headD 0}", ls.map (keyIn c))
  (⟨resolved, labels.map (fun (l, b, q) => (s!"{l}@{b}", q)) ++ keyed, tbls ++ keyedTables⟩,
   lits.toList, next, nb, vns, frames.headD [])

private theorem forIn'_congr_dm {α β : Type} (f g : α → β → DM (ForInStep β))
    (l : List α) (b : β) (s : DState)
    (hfg : ∀ x b' s', (f x b').run s' = (g x b').run s') :
    (forIn' l b (fun a _ b => f a b)).run s = (forIn' l b (fun a _ b => g a b)).run s := by
  induction l generalizing b s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn'_cons, List.forIn'_cons]
    simp only [Bind.bind, StateT.bind, StateT.run]
    have hstep := hfg x b s
    simp only [StateT.run] at hstep
    rw [hstep]
    cases (g x b) s with
    | error e => rfl
    | ok p =>
      rcases p with ⟨step, s'⟩
      cases step with
      | done d => rfl
      | yield b' => exact ih b' s'

/-- Factor `readBody` (with no callable functions, `fuel = 0`, `top = 0`) into
    `forIn` over `readBodySimpleStep used V` followed by `readBodyFinalize`. -/
theorem readBody_eq_forIn (used : List PTX.SReg) (V : Vars) (frames0 : List Frame) (items : List BItem)
    (localNames : List String) (modFrame : Frame)
    (rbEnd : ReadBodyAcc) (rsEnd : DState)
    (hLoop : (forIn items (frames0, [0], 1, (gridRegs used).regs.length, localNames, #[], #[], [], [], [], [])
      (readBodySimpleStep used V)).run (gridRegs used) = .ok (rbEnd, rsEnd)) :
    (readBody { name := fun _ => none, sreg := gridSlot used } V frames0 (gridRegs used).regs.length localNames items 1
      { funcs := [], module := modFrame } 0).run (gridRegs used) =
      .ok (readBodyFinalize rbEnd, rsEnd) := by
  unfold readBody
  refine stateT_run_bind_ok (a := rbEnd) (s1 := rsEnd) ?hL rfl
  rw [← hLoop]
  apply forIn'_congr_dm
  intro it acc st
  rcases acc with ⟨frames, blocks, nb, next, vns, lits, code, labels, tables, keyed, keyedTables⟩
  cases it with
  | «open» => rfl
  | close => rfl
  | label l => rfl
  | targets l ls => rfl
  | decl d =>
    dsimp only [readBodySimpleStep]
    by_cases h1 : (d.space == "reg") = true
    · simp only [h1, ↓reduceIte, Bind.bind, StateT.bind, Pure.pure, StateT.pure, StateT.run]
      cases (liftM (regNamesOf d next) : DM Frame) st with
      | error e => rfl
      | ok p => rfl
    · by_cases h2 : (d.space == "param") = true
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bind.bind, StateT.bind, Pure.pure, StateT.pure, StateT.run]
        cases (liftM (frameVars d) : DM Frame) st with
        | error e => rfl
        | ok p => rfl
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bind.bind, StateT.bind, Pure.pure, StateT.pure, StateT.run, Except.bind, Except.pure]
  | stmt sl =>
    dsimp only [readBodySimpleStep]
    have hcall : ((callOf sl).bind fun (u, rs, f, as) =>
        (([] : List (String × Func)).lookup f).map (u, rs, f, as, ·)) = none := by
      cases callOf sl <;> rfl
    simp only [hcall, Bind.bind, StateT.bind, Pure.pure, StateT.pure, StateT.run]

end PtxSym
