import SigabaNeoStd.GPU.PTX.Decoding

/-! # Decoding an entry together with the device functions it calls

`decodeKernelText_of_steps` covers a module whose only items are an entry and
at most one shared array. This statement covers any module items, including
definitions of device functions, which Lachesis reads in place at each call. -/

namespace PtxSym.Calls

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front

set_option maxHeartbeats 3200000

theorem decodeKernelText_of_calls
    {text ver nm : String} {ts ts1 : List Tok} {tops : List Top} {ps : List Decl}
    {body calls : List BItem} {dirs : List PTX.EntryDir} {funcs : List (String × Func)}
    {called : List Func} {ds modDecls locals : List Decl} {formals : List String}
    {texts : Array String} {decls : List PTX.VarDecl} {named : List ℕ}
    {layout} {V : Vars} {frames : List Frame} {modFrame : Frame} {localNames : List String}
    {b : Body} {lits : List ℕ} {nx nb : ℕ} {vns' : List String} {fr : Frame} {st : DState}
    {instrs : List (Guard Reg × Instr Reg)} {labelsOut} {used : List PTX.SReg}
    {ext : Option String} {base : ℕ} {rc : Bool} {least : ℕ × ℕ × ℕ}
    (hLex : lex text = some (.word ".version" :: .word ver :: .word ".target" :: ts))
    (hTargets : targetsOf ts = .ok ts1)
    (hTops : topsOf ts1 = .ok tops)
    (hAddr : tops.filterMap (fun | .addressSize n => some n | _ => none) = [64])
    (hEntry : tops.filterMap (fun
      | .entry n p ds b => if (some nm).all (· == n) then some (n, p, ds, b) else none
      | _ => none) = [(nm, ps, dirs, body)])
    (hDir : PTX.checkEntryDirectives dirs = .ok ())
    (hFns : tops.filterMap (fun | .func n f => some (n, f) | _ => none) = funcs)
    (hOnceF : onceEach (m := Except String) (funcs.map (·.1)) (fun x =>
      s!"not covered: .func {x} defined twice") = Except.ok ())
    (hReach : reachable funcs body = called)
    (hCalls : called.flatMap (·.body) = calls)
    (hLocal : (bodyVars calls).any (fun d => d.space != "local" || d.linkage.isSome) = false)
    (hReg : registerPool dirs (dirs.findSome? fun
        | .reqntid e | .maxntid e => some (PTX.vol e) | _ => none)
        ((body ++ calls).filterMap fun | .stmt s => some s | _ => none) = .ok ())
    (hGroup : kernelGroup ((body ++ calls).filterMap fun | .stmt s => some s | _ => none) = .ok false)
    (hPeers : needsPeers ((body ++ calls).filterMap fun | .stmt s => some s | _ => none) = false)
    (hNoCl : (dirs.findSome? fun | .reqnctapercluster e => some e | _ => none) = none)
    (hNoReq : (dirs.findSome? fun | .reqntid e => some e | _ => none) = none)
    (hLaunch : (PTX.checkLaunchDirectives dirs
        { grid := (1, 1, 1), block := (1, 1, 1), cluster := some (1, 1, 1) }).mapError
        (s!"refused: a kernel whose directives admit no launch, its least failing: {·}") =
          Except.ok least)
    (hDecls : tops.filterMap (fun | .decl e => some e | _ => none) = ds)
    (hParam : ds.any (·.space == "param") = false)
    (hNoReg : ds.any (·.space == "reg") = false)
    (hOnce : onceEach (m := Except String)
        ([nm] ++ ds.flatMap fun d => d.items.map (·.name)) (fun x =>
        s!"not covered: {x} declared more than once in the module, the model reads one declaration per name (S:49837-49840)") = Except.ok ())
    (hNoExtern : (ds ++ ps ++ body.filterMap fun | .decl d => some d | _ => none).find?
      (fun d => d.linkage == some "extern" && d.space != "shared") = none)
    (hMod : ds.filter (·.space != "const") = modDecls)
    (hInline : inlineVars funcs funcs.length body = locals)
    (hVars : varsOf (modDecls ++ ps ++ locals) = .ok (texts, decls))
    (hFormals : (called.flatMap fun f => (f.rets ++ f.ps).flatMap (·.items.map (·.name))) = formals)
    (hNamed : namedOf texts decls (nm :: formals) (body ++ calls) = .ok named)
    (hExt : (decls.flatMap fun d =>
      if d.linkage == .extern then d.items.filter (named.contains ·.varId) else []).head?.map
        (fun i => (apart texts).getD i.varId "") = ext)
    (hLayout : PTX.buildLayout (decls.drop modDecls.length ++ decls.take modDecls.length) named = .ok layout)
    (hV : Vars.of (apart texts) layout = .ok V)
    (hUsed : launchedUsedOf (body ++ calls) = used)
    (hBase : (modDecls.map (·.items.length)).sum = base)
    (hModFrame : frameOf V texts (apart texts) (List.range base) = modFrame)
    (hFrames : [[], frameOf V texts (apart texts) (List.range' base ps.length), modFrame] = frames)
    (hDrop : (apart texts).toList.drop (base + ps.length) = localNames)
    (hCarry : (!funcs.isEmpty && ((body ++ calls).filterMap fun | .stmt s => some s | _ => none).any fun s =>
        ["addc", "subc", "madc"].contains (s.op.headD "")) = rc)
    (hRead : (readBody { name := fun _ => none, sreg := gridSlot used } V frames
        (gridRegs used).regs.length localNames body 1
        { funcs := funcs, module := modFrame, readsCarry := rc } funcs.length).run
        (gridRegs used) = .ok ((b, lits, nx, nb, vns', fr), st))
    (hCode : codeOf [b] = .ok (instrs, labelsOut)) :
    decodeKernelText text (some nm) = .ok {
      body := instrs, sregs := used, V := V, ext := ext,
      dirs := dirs, peers := false, paired := false, warned := st.warned
    } := by
  have hCheckClu : checkCluster false (1, 1, 1) = .ok () := rfl
  let vd : Except String Unit := do
    onceEach (m := Except String)
      ((some nm).toList ++ ds.flatMap fun e => e.items.map (·.name))
      fun x => s!"not covered: {x} declared more than once in the module, the model reads one declaration per name (S:49837-49840)"
    let bodyDecls := body.filterMap fun | BItem.decl d => some d | _ => none
    if let some e := (ds ++ ps ++ bodyDecls).find?
        (fun e => e.linkage == some "extern" && e.space != "shared") then
      throw s!"not covered: .extern .{e.space} {", ".intercalate (e.items.map (·.name))}, external linkage (S:49837-49840, S:49852)"
  have hCheckVD : vd = Except.ok () := by
    simp only [vd, Option.toList_some, Bind.bind, Except.bind, hOnce]
    erw [hNoExtern]
    rfl
  unfold decodeKernelText
  rw [hLex]
  dsimp only
  simp only [Bind.bind, Except.bind, hTargets, hTops]
  erw [hAddr, hEntry]
  simp only [Pure.pure, Except.pure, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hDir]
  erw [hFns]
  simp only [hOnceF, hReach, hCalls, hLocal, Bool.false_eq_true, ↓reduceIte]
  erw [hReg]; dsimp only
  erw [hGroup]; dsimp only
  erw [hPeers, hNoCl, hNoReq]
  simp only [Option.getD_none]
  simp only [Bool.false_eq_true, ↓reduceIte, hCheckClu, hLaunch]
  erw [hDecls]
  simp only [hParam, hNoReg, Bool.false_eq_true, ↓reduceIte, hMod, hBase, hInline,
    hVars, hFormals, hNamed, hLayout, hV, hUsed, hDrop, hModFrame, hFrames, hExt]
  subst hCarry
  have hResult :
      (Except.bind vd fun _ =>
        Except.bind
          (StateT.run
            (readBody { name := fun _ => none, sreg := gridSlot used } V
              frames (gridRegs used).regs.length localNames body 1
              { funcs := funcs,
                readsCarry := !funcs.isEmpty &&
                  ((body ++ calls).filterMap fun | .stmt s => some s | _ => none).any fun s =>
                    ["addc", "subc", "madc"].contains (s.op.headD ""),
                module := modFrame } funcs.length)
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

end PtxSym.Calls
