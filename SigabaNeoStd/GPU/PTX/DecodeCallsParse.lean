import SigabaNeoStd.GPU.PTX.Decoding

/-! # Checked parsing of a module with device functions

The body reader of `Decoding.lean` covers a kernel whose body has no nested
block. A call sequence emitted by nvcc opens a block, declares its `.param`
variables and closes the block again. These statements cover such bodies at
any depth, a body followed by further module items, and the module reader
for prototypes and definitions of device functions. -/

namespace PtxSym.Calls

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front

set_option maxHeartbeats 1600000

private theorem span_sep (s rest : List Tok) (hs : s.all (· != .punct ';') = true) :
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

/-- The `}` closing a body, with the module's remaining tokens after it. -/
theorem body_close (n : ℕ) (rest : List Tok) :
    bodyOf.go (n + 1) 0 (.punct '}' :: rest) = .ok ([], rest) := by
  rw [bodyOf.go]
  · rfl
  · simp
  · intro s r h; cases h

theorem body_open {n d : ℕ} {ts : List Tok} {is : List BItem} {rem : List Tok}
    (h : bodyOf.go n (d + 1) ts = .ok (is, rem)) :
    bodyOf.go (n + 1) d (.punct '{' :: ts) = .ok (.open :: is, rem) := by
  rw [bodyOf.go]
  · split
    · rename_i ts' hts'; cbv at hts'; cases hts'
    · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, h]
  · simp
  · intro s r h; cases h

theorem body_shut {n d : ℕ} {ts : List Tok} {is : List BItem} {rem : List Tok}
    (h : bodyOf.go n d ts = .ok (is, rem)) :
    bodyOf.go (n + 1) (d + 1) (.punct '}' :: ts) = .ok (.close :: is, rem) := by
  rw [bodyOf.go]
  · split
    · rename_i ts' hts'; cbv at hts'; cases hts'
    · have hz : (d + 1 == 0) = false := by simp
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hz, Bool.false_eq_true, ↓reduceIte,
        Nat.add_sub_cancel, h]
  · simp
  · intro s r h; cases h

/-- One declaration at any depth. -/
theorem body_decl {n d : ℕ} {c rest : List Tok} {dc : Decl} {w : String}
    {is : List BItem} {rem : List Tok}
    (hw : w = ".reg" ∨ w = ".shared" ∨ w = ".local" ∨ w = ".param")
    (hDecl : ∀ r, declStmt (.word w :: c ++ r) = .ok (dc, r))
    (hRest : bodyOf.go n d rest = .ok (is, rem)) :
    bodyOf.go (n + 1) d (.word w :: c ++ rest) = .ok (.decl dc :: is, rem) := by
  have h1 : (w.endsWith ":" && !w.endsWith "::") = false := by
    rcases hw with rfl | rfl | rfl | rfl <;> cbv
  have h2 : (w == ".calltargets" || w == ".callprototype") = false := by
    rcases hw with rfl | rfl | rfl | rfl <;> cbv
  have h3 : w.startsWith "." = true := by rcases hw with rfl | rfl | rfl | rfl <;> cbv
  have hD := hDecl rest
  simp only [List.cons_append] at hD ⊢
  rw [bodyOf.go]
  · split
    · rename_i ts' hts'
      rcases hw with rfl | rfl | rfl | rfl <;> cbv at hts' <;> cases hts'
    · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
        Pure.pure, Except.pure, hD, hRest]
  · simp
  · intro s r heq
    injection heq with h1
    injection h1 with h2
    rcases hw with rfl | rfl | rfl | rfl <;> exact absurd h2 (by decide)

private theorem no_targets {c : SimpleBodyTok} {ob : Option BItem} (h : c.parse = some ob) :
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

private theorem body_token {n d : ℕ} {c : SimpleBodyTok} {rest : List Tok}
    {ob : Option BItem} {is : List BItem} {rem : List Tok}
    (hNoBT : match rest with | .word ".branchtargets" :: _ => false | _ => true)
    (hParse : c.parse = some ob)
    (hRest : bodyOf.go n d rest = .ok (is, rem)) :
    bodyOf.go (n + 1) d (c.toks ++ rest) =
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
          (t :: ts, .punct ';' :: rest) := span_sep (t :: ts) rest hNoSemi
      have hStmtCall : bodyOf.stmt ((t :: ts) ++ .punct ';' :: rest) d =
          .ok (.stmt st, d, rest) := by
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

/-- A run of labels, pragmas and statements at any depth. -/
theorem body_simple {n d : ℕ} {chunks : List SimpleBodyTok} {rest : List Tok}
    {its is : List BItem} {rem : List Tok}
    (hNoBT : match rest with | .word ".branchtargets" :: _ => false | _ => true)
    (hParse : parseSimpleBodyChunk chunks = some its)
    (hRest : bodyOf.go n d rest = .ok (is, rem)) :
    bodyOf.go (n + chunks.length) d (chunks.flatMap SimpleBodyTok.toks ++ rest) =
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
              have h2 := no_targets hc2
              cases ht : c2.toks with
              | nil =>
                cases c2 with
                | pragma _ => simp [SimpleBodyTok.toks] at ht
                | label _ => simp [SimpleBodyTok.toks] at ht
                | stmt s => simp [SimpleBodyTok.toks] at ht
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
        have hStep := body_token hNoBT' hc hTail
        simp only [List.length_cons, List.flatMap_cons, List.append_assoc]
        have hAdd : n + (cs.length + 1) = (n + cs.length) + 1 := by omega
        rw [hAdd, hStep]
        cases ob <;> rfl

/-! ## Module items -/

theorem tops_nil (n : ℕ) : topsOf.go n [] = .ok [] := by
  cases n <;> rfl

theorem tops_address {n : ℕ} {r : List Tok} {rest : List Top}
    (h : topsOf.go n r = .ok rest) :
    topsOf.go (n + 1) (.word ".address_size" :: .word "64" :: r) = .ok (.addressSize 64 :: rest) := by
  have h64 : natOf "64" = .ok 64 := rfl
  have hd : debugDir (.word ".address_size" :: .word "64" :: r) = none := by cbv
  rw [topsOf.go]
  · simp only [hd, h64, h, Bind.bind, Except.bind, Pure.pure, Except.pure, List.singleton_append]
  · simp
  · intro _ _ h; simp at h
  · intro _ h; simp at h

/-- A prototype is read and dropped. A definition is kept under its name. -/
theorem tops_func {n : ℕ} {c r : List Tok} {rest : List Top} {f : Option (String × Func)}
    (hf : topsOf.func c = .ok (f, r)) (h : topsOf.go n r = .ok rest) :
    topsOf.go (n + 1) (.word ".func" :: c) =
      .ok (f.toList.map (fun (nm, F) => Top.func nm F) ++ rest) := by
  have hd : debugDir (.word ".func" :: c) = none := by cbv
  rw [topsOf.go]
  · simp only [hd, hf, h, Bind.bind, Except.bind, Pure.pure, Except.pure]
  · simp
  · intro _ _ h; simp at h
  · intro _ h; simp at h

theorem tops_proto {n : ℕ} {c r : List Tok} {rest : List Top}
    (hf : topsOf.func c = .ok (none, r)) (h : topsOf.go n r = .ok rest) :
    topsOf.go (n + 1) (.word ".func" :: c) = .ok rest :=
  tops_func hf h

theorem tops_def {n : ℕ} {c r : List Tok} {rest : List Top} {nm : String} {F : Func}
    (hf : topsOf.func c = .ok (some (nm, F), r)) (h : topsOf.go n r = .ok rest) :
    topsOf.go (n + 1) (.word ".func" :: c) = .ok (.func nm F :: rest) :=
  tops_func hf h

theorem tops_entry {n : ℕ} {nm : String} {c r : List Tok} {rest : List Top} {e : Top}
    (he : topsOf.entry (.word nm :: .punct '(' :: c) = .ok (e, r)) (h : topsOf.go n r = .ok rest) :
    topsOf.go (n + 1) (.word ".visible" :: .word ".entry" :: .word nm :: .punct '(' :: c) =
      .ok (e :: rest) := by
  have hd : debugDir (.word ".visible" :: .word ".entry" :: .word nm :: .punct '(' :: c) = none := by cbv
  rw [topsOf.go]
  · simp only [hd, he, h, Bind.bind, Except.bind, Pure.pure, Except.pure, List.singleton_append]
  · simp
  · intro _ _ h; simp at h
  · intro _ h; simp at h

/-- A module-level shared byte array in either of the two forms of `sharedPrefix`. -/
theorem tops_shared {n : ℕ} {p : String × Option ℕ} {d : Decl} {r : List Tok} {rest : List Top}
    (hd : ∀ r, declStmt (sharedPrefix p ++ r) = .ok (d, r)) (h : topsOf.go n r = .ok rest) :
    topsOf.go (n + 1) (sharedPrefix p ++ r) = .ok (.decl d :: rest) := by
  have cut : topsOf.go (n + 1) (sharedPrefix p ++ r) =
      Except.bind (declStmt (sharedPrefix p ++ r)) (fun z =>
        Except.bind (topsOf.go n z.2) (fun v => Except.ok (Top.decl z.1 :: v))) := by
    have hDebug : debugDir (sharedPrefix p ++ r) = none := by
      rcases p with ⟨name, _ | size⟩ <;> cbv
    rcases p with ⟨name, _ | size⟩
    all_goals
      simp only [sharedPrefix, List.cons_append, List.nil_append] at hDebug ⊢
      rw [topsOf.go]
      · simp only [hDebug, Bind.bind, Except.bind, Pure.pure, Except.pure, List.singleton_append]
        rfl
      · simp
      · intro _ _ h; simp at h
      · intro _ h; simp at h
  rw [cut, hd]
  simp only [Except.bind, h]

theorem entry_def {nm : String} {paramToks dirToks bodyToks rest : List Tok} {ps : List Decl}
    {dirs : List PTX.EntryDir} {body : List BItem}
    (hParams : ∀ r, paramsOf (paramToks ++ r) = .ok (ps, dirToks ++ r))
    (hDirs : ∀ r, dirsOf (dirToks ++ .punct '{' :: r) = .ok (dirs, .punct '{' :: r))
    (hBody : bodyOf bodyToks = .ok (body, rest)) :
    topsOf.entry (.word nm :: .punct '(' :: (paramToks ++ .punct '{' :: bodyToks)) =
      .ok (.entry nm ps dirs body, rest) := by
  unfold topsOf.entry
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hParams, hDirs, hBody]

/-- A definition `.func (rets) name (params) { body }`. -/
theorem func_def {nm : String} {retToks paramToks bodyToks rest : List Tok} {rets ps : List Decl}
    {body : List BItem}
    (hRets : ∀ r, paramsOf (retToks ++ r) = .ok (rets, r))
    (hName : nm.startsWith "." = false)
    (hParams : ∀ r, paramsOf (paramToks ++ r) = .ok (ps, r))
    (hBody : bodyOf bodyToks = .ok (body, rest)) :
    topsOf.func (.punct '(' :: (retToks ++ .word nm :: .punct '(' :: (paramToks ++ .punct '{' :: bodyToks))) =
      .ok (some (nm, ⟨rets, ps, body⟩), rest) := by
  unfold topsOf.func
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hRets, hParams, hName, hBody,
    Bool.false_eq_true, ↓reduceIte]

/-- A prototype `.func (rets) name (params);`. -/
theorem func_proto {nm : String} {retToks paramToks rest : List Tok} {rets ps : List Decl}
    (hRets : ∀ r, paramsOf (retToks ++ r) = .ok (rets, r))
    (hName : nm.startsWith "." = false)
    (hParams : ∀ r, paramsOf (paramToks ++ r) = .ok (ps, r)) :
    topsOf.func (.punct '(' :: (retToks ++ .word nm :: .punct '(' :: (paramToks ++ .punct ';' :: rest))) =
      .ok (none, rest) := by
  unfold topsOf.func
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hRets, hParams, hName,
    Bool.false_eq_true, ↓reduceIte]

end PtxSym.Calls
