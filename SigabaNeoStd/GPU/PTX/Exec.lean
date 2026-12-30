import SigabaNeoStd.GPU.PTX.Framework

/-! Reusable single-thread PTX lemmas for ABI v1. These cover
initialization, heap and parameter locations, nonblocking instructions,
deterministic stepping and exit. -/

namespace PtxSym

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! ## 1. Simple-body non-blocking guarantee (`bodyIsSimple`) -/

def instrIsSimple : Instr Reg → Bool
  | .alu ..        => true
  | .ld .weak ..   => true
  | .st .weak ..   => true
  | .bra _         => true
  | .exit          => true
  | _              => false

def bodyIsSimple (code : List (Guard Reg × Instr Reg)) : Bool :=
  code.all fun (_, i) => instrIsSimple i

theorem no_blocks_of_bodyIsSimple {env : Env Reg Loc} (hSimple : bodyIsSimple env.code = true)
    (s : TState Reg) (r : StepOut Loc) (s' : TState Reg) (hv : Valid env s r s') :
    r.unit = [] ∧ ∀ b ∈ r.own, ∀ o ∈ b, (match o with | .acc a => a.op.blocks = false | _ => True) := by
  unfold Valid at hv
  cases hc : env.code[s.pc]? with
  | none => rw [hc] at hv; exact hv.elim
  | some gi =>
    rw [hc] at hv
    obtain ⟨g, i⟩ := gi
    have hi_mem : (g, i) ∈ env.code := List.mem_of_getElem? hc
    have hsi : instrIsSimple i = true := (List.all_eq_true.mp hSimple) (g, i) hi_mem
    obtain ⟨c, hstep⟩ := hv
    unfold step at hstep
    cases hflt : s.fault with
    | true => simp [hflt] at hstep
    | false =>
      cases hg : g.eval env s with
      | none => simp [hflt, hg] at hstep
      | some gval =>
        simp only [hflt, hg, Bind.bind, Option.bind] at hstep
        split_ifs at hstep with hgt
        · cases i with
          | alu o d srcs =>
            cases h1 : srcs.mapM (s.val env) with
            | none => simp [Instr.step, h1] at hstep
            | some vs =>
              by_cases h2 : srcs.length = o.arity ∧ o.gives vs c = true
              · simp [Instr.step, h1, h2] at hstep
                rcases hstep with ⟨hr, _⟩; subst hr; simp
              · simp [Instr.step, h1, h2] at hstep
          | bra t =>
            simp [Instr.step] at hstep
            rcases hstep with ⟨hr, _⟩; subst hr; simp
          | exit =>
            simp [Instr.step] at hstep
            rcases hstep with ⟨hr, _⟩; subst hr; simp
          | ld sem sp k ds a =>
            cases sem with
            | weak =>
              cases h1 : s.val env a with
              | none => simp [Instr.step, loadStep, h1] at hstep
              | some addr =>
                cases h2 : env.elems sp k ds.length addr with
                | none => simp [Instr.step, loadStep, h1, h2] at hstep
                | some ls =>
                  simp only [Instr.step, loadStep, h1, h2, Bind.bind, Option.bind,
                    Option.pure_def, guard] at hstep
                  split_ifs at hstep with h3
                  · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                    rcases hstep with ⟨hr, _⟩; subst hr
                    refine ⟨rfl, ?_⟩
                    intro b hb o ho
                    simp only [List.mem_singleton] at hb; subst hb
                    rcases List.mem_map.mp ho with ⟨⟨_, _, _⟩, _, rfl⟩
                    rfl
                  · exact absurd trivial h3
            | strong _ _ => simp [instrIsSimple] at hsi
          | st sem sp k a xs =>
            cases sem with
            | weak =>
              cases h1 : s.val env a with
              | none => simp [Instr.step, h1] at hstep
              | some addr =>
                cases h2 : xs.mapM (s.val env) with
                | none => simp [Instr.step, h1, h2] at hstep
                | some vs =>
                  cases h3 : env.elems sp k xs.length addr with
                  | none => simp [Instr.step, h1, h2, h3] at hstep
                  | some ls =>
                    simp [Instr.step, h1, h2, h3] at hstep
                    rcases hstep with ⟨hr, _⟩; subst hr
                    refine ⟨rfl, ?_⟩
                    intro b hb o ho
                    simp only [List.mem_singleton] at hb; subst hb
                    rcases List.mem_map.mp ho with ⟨⟨_, _⟩, _, rfl⟩
                    rfl
            | strong _ _ => simp [instrIsSimple] at hsi
          | _ => simp [instrIsSimple] at hsi
        · simp at hstep; rcases hstep with ⟨hr, _⟩; subst hr; simp

/-! ## 2. `init_ok` and `space_ok` for `d.prog ℓ` -/

theorem prog_init_ok (d : KDecoded) (ℓ : KLaunch) (l : Loc) :
    ((ℓ.prog d).init l).owed = false ∧ (Ordinary l → ((ℓ.prog d).init l).obj = false) := by
  change (ℓ.init d l).owed = false ∧ (Ordinary l → (ℓ.init d l).obj = false)
  unfold KLaunch.init Loc.init
  cases l with
  | byte v who off =>
    cases who with
    | none =>
      dsimp only
      cases (d.params.zip ℓ.args).find? (·.1.name == v) with
      | some p => simp [Val.owed, Val.obj]
      | none =>
        cases d.V.vars.find? (·.name == v) with
        | some x => simp [Val.owed, Val.obj]
        | none => simp [Val.owed, Val.obj]
    | some _ =>
      refine ⟨rfl, fun hord => ?_⟩
      rcases hord with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | heap k off =>
    dsimp only
    cases (ℓ.allocs[k]?).bind (·.init off) with
    | some n => simp [Val.owed, Val.obj]
    | none => simp [Val.owed, Val.obj]
  | _ =>
    refine ⟨rfl, fun hord => by rcases hord with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h⟩

theorem prog_space_ok (d : KDecoded) (ℓ : KLaunch) (l : Loc) (hord : Ordinary l) :
    (ℓ.prog d).space l ≠ .shared ∧ (ℓ.prog d).space l ≠ .tmem := by
  change d.V.spaceOf l ≠ .shared ∧ d.V.spaceOf l ≠ .tmem
  rcases hord with ⟨k, off, rfl⟩ | ⟨v, off, rfl⟩
  · simp [Vars.spaceOf]
  · simp only [Vars.spaceOf]; split_ifs <;> decide

/-! ## 3. Single-step `Valid` and `step_det` lemmas -/

theorem ptx_step_alu {env : Env Reg Loc} {s : TState Reg} {o : AluOp} {dst : Reg}
    {srcs : List (Src Reg)} {vals : List ℕ}
    (hFault : s.fault = false)
    (hCode : env.code[s.pc]? = some (none, .alu o dst srcs))
    (hArity : srcs.length = o.arity)
    (hVals : srcs.mapM (s.val env) = some vals)
    (hUnspec : o.unspec vals = none) :
    Valid env s recPure (s.set dst (o.apply vals)).adv ∧
    ∀ r s', Valid env s r s' → r = recPure ∧ s' = (s.set dst (o.apply vals)).adv := by
  have hstep_eq : ∀ n : ℕ, step env s none (.alu o dst srcs) n =
      if n == o.apply vals then some (recPure, (s.set dst n).adv) else none := fun n => by
    unfold step Instr.step
    by_cases h : (n == o.apply vals) = true
    · simp [hFault, Guard.eval, hArity, hVals, AluOp.gives, hUnspec, h, recPure]
    · simp [hFault, Guard.eval, hArity, hVals, AluOp.gives, hUnspec, h]
  refine ⟨?_, ?_⟩
  · unfold Valid; rw [hCode]
    exact ⟨o.apply vals, by rw [hstep_eq]; simp⟩
  · intro r s' hv
    unfold Valid at hv; rw [hCode] at hv
    obtain ⟨n, hn⟩ := hv
    rw [hstep_eq] at hn
    by_cases heq : (n == o.apply vals) = true
    · rw [ite_eq_left heq] at hn
      have hne : n = o.apply vals := beq_iff_eq.mp heq
      subst hne
      injection hn with hp; injection hp with h1 h2; exact ⟨h1.symm, h2.symm⟩
    · rw [ite_eq_right heq] at hn; cases hn

theorem ptx_step_bra_taken {env : Env Reg Loc} {s : TState Reg} {g : Guard Reg} {tgt : ℕ}
    (hFault : s.fault = false)
    (hCode : env.code[s.pc]? = some (g, .bra tgt))
    (hGuard : g.eval env s = some true) :
    Valid env s recPure { s with pc := tgt } ∧
    ∀ r s', Valid env s r s' → r = recPure ∧ s' = { s with pc := tgt } := by
  have hstep_eq : step env s g (.bra tgt) () = some (recPure, { s with pc := tgt }) := by
    unfold step Instr.step
    simp [hFault, hGuard, recPure]
  refine ⟨?_, ?_⟩
  · unfold Valid; rw [hCode]; exact ⟨(), hstep_eq⟩
  · intro r s' hv
    unfold Valid at hv; rw [hCode] at hv
    obtain ⟨u, hu⟩ := hv; cases u
    rw [hstep_eq] at hu; injection hu with hp; injection hp with h1 h2; exact ⟨h1.symm, h2.symm⟩

theorem ptx_step_bra_fall {env : Env Reg Loc} {s : TState Reg} {g : Guard Reg} {tgt : ℕ}
    (hFault : s.fault = false)
    (hCode : env.code[s.pc]? = some (g, .bra tgt))
    (hGuard : g.eval env s = some false) :
    Valid env s recPure s.adv ∧
    ∀ r s', Valid env s r s' → r = recPure ∧ s' = s.adv := by
  have hstep_eq : step env s g (.bra tgt) () = some (recPure, s.adv) := by
    unfold step
    simp [hFault, hGuard, recPure]
  refine ⟨?_, ?_⟩
  · unfold Valid; rw [hCode]; exact ⟨(), hstep_eq⟩
  · intro r s' hv
    unfold Valid at hv; rw [hCode] at hv
    obtain ⟨u, hu⟩ := hv; cases u
    rw [hstep_eq] at hu; injection hu with hp; injection hp with h1 h2; exact ⟨h1.symm, h2.symm⟩

theorem ptx_step_exit {env : Env Reg Loc} {s : TState Reg}
    (hFault : s.fault = false)
    (hCode : env.code[s.pc]? = some (none, .exit)) :
    Valid env s recExit { s with pc := env.code.length } ∧
    ∀ r s', Valid env s r s' → r = recExit ∧ s' = { s with pc := env.code.length } := by
  have hstep_eq : step env s none .exit () = some (recExit, { s with pc := env.code.length }) := by
    unfold step Instr.step; simp [hFault, Guard.eval, recExit]
  refine ⟨?_, ?_⟩
  · unfold Valid; rw [hCode]; exact ⟨(), hstep_eq⟩
  · intro r s' hv
    unfold Valid at hv; rw [hCode] at hv
    obtain ⟨u, hu⟩ := hv; cases u
    rw [hstep_eq] at hu; injection hu with hp; injection hp with h1 h2; exact ⟨h1.symm, h2.symm⟩

theorem ptx_step_ld {env : Env Reg Loc} {s : TState Reg} {sp : Win} {k : ℕ}
    {dst : Reg} {addrSrc : Src Reg} {addr : ℕ} {ls : List Loc} {v : ℕ}
    (hFault : s.fault = false)
    (hCode : env.code[s.pc]? = some (none, .ld .weak sp k [dst] addrSrc))
    (hAddr : s.val env addrSrc = some addr)
    (hElems : env.elems sp k 1 addr = some [ls])
    (hVlt : v < 2 ^ (8 * k)) :
    Valid env s (recRead ls v) (s.set dst v).adv ∧
    ∀ r s', Valid env s r s' →
      ∃ rv : Val, r = ⟨[[.acc ⟨ls, .read .weak .ret rv⟩]], []⟩ ∧ (rv = .num v → s' = (s.set dst v).adv) := by
  refine ⟨?_, ?_⟩
  · unfold Valid; rw [hCode]
    refine ⟨[(.num v, v)], ?_⟩
    unfold step Instr.step loadStep
    simp [hFault, Guard.eval, hAddr, hElems, Loaded, Nat.mod_eq_of_lt hVlt, recRead]
  · intro r s' hv
    unfold Valid at hv; rw [hCode] at hv
    obtain ⟨cs, hcs⟩ := hv
    unfold step Instr.step loadStep at hcs
    simp only [hFault, Guard.eval,
      ↓reduceIte, hAddr, hElems, List.length_singleton, Bind.bind, Option.bind,
      Option.pure_def, guard] at hcs
    split_ifs at hcs with hg
    simp only [Option.some.injEq, Prod.mk.injEq] at hcs
    rcases hcs with ⟨hr, hs'⟩
    obtain ⟨hlen1, hld⟩ := hg
    cases cs with
    | nil => simp at hlen1
    | cons p rest =>
      cases rest with
      | cons _ _ => simp at hlen1
      | nil =>
        obtain ⟨rv, n⟩ := p
        have hld0 : Loaded k rv n := hld (rv, n) List.mem_cons_self
        simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
          List.foldl_cons, List.foldl_nil] at hr hs'
        refine ⟨rv, hr.symm, fun hrv => ?_⟩
        subst hrv
        simp only [Loaded, Nat.mod_eq_of_lt hVlt] at hld0
        subst hld0
        exact hs'.symm

theorem ptx_step_st {env : Env Reg Loc} {s : TState Reg} {k : ℕ} {sp : Win}
    {addrSrc valSrc : Src Reg} {addr x : ℕ} {ls : List Loc}
    (hFault : s.fault = false)
    (hCode : env.code[s.pc]? = some (none, .st .weak sp k addrSrc [valSrc]))
    (hAddr : s.val env addrSrc = some addr)
    (hVal : s.val env valSrc = some x)
    (hElems : env.elems sp k 1 addr = some [ls]) :
    Valid env s (recWrite ls (x % 2 ^ (8 * k))) s.adv ∧
    ∀ r s', Valid env s r s' → r = recWrite ls (x % 2 ^ (8 * k)) ∧ s' = s.adv := by
  have hstep_eq : step env s none (.st .weak sp k addrSrc [valSrc]) () =
      some (recWrite ls (x % 2 ^ (8 * k)), s.adv) := by
    unfold step Instr.step
    simp [hFault, Guard.eval, hAddr, hVal, hElems, recWrite]
  refine ⟨?_, ?_⟩
  · unfold Valid; rw [hCode]; exact ⟨(), hstep_eq⟩
  · intro r s' hv
    unfold Valid at hv; rw [hCode] at hv
    obtain ⟨u, hu⟩ := hv; cases u
    rw [hstep_eq] at hu; injection hu with hp; injection hp with h1 h2; exact ⟨h1.symm, h2.symm⟩

theorem ptx_end_exited {env : Env Reg Loc} {s : TState Reg} (hpc : s.pc = env.code.length) :
    Exited env s ∧ ∀ r s', ¬ Valid env s r s' := by
  have hnone : env.code[s.pc]? = none := List.getElem?_eq_none (by omega)
  exact ⟨hnone, fun r s' hv => by unfold Valid at hv; rw [hnone] at hv; exact hv⟩

/-! ## 4. Addressing (`Env.elems`) for `.param` and `.sp .global` heap allocations -/

/-- An aligned address in a disjoint allocation has exactly this location,
independently of the kernel's static or dynamic shared memory. -/
theorem allocLoc_at {d : KDecoded} {ℓ : KLaunch} (hAdm : ℓ.Admits d)
    {k : ℕ} {A : Alloc} (hAlloc : ℓ.allocs[k]? = some A)
    {al addr : ℕ} (hAl : addr % al = 0)
    (hLo : A.base ≤ addr) (hHi : addr < A.base + A.size) :
    ℓ.allocLoc al addr = some (.heap k (addr - A.base)) := by
  unfold KLaunch.allocLoc
  rw [ite_eq_left hAl]
  have hDisj := hAdm.2.2.2.2.2.1
  have hfind : ∀ (l : List (Alloc × ℕ)),
      (∀ p ∈ l, ℓ.allocs[p.2]? = some p.1) →
      (A, k) ∈ l →
      (l.findSome? fun (B, idx) =>
        if B.base ≤ addr ∧ addr < B.base + B.size then some (Loc.heap idx (addr - B.base)) else none) =
      some (Loc.heap k (addr - A.base)) := by
    intro l hmem_all hAk_in
    induction l with
    | nil => cases hAk_in
    | cons hd tl ih =>
      rcases hd with ⟨B, idx⟩
      simp only [List.findSome?_cons]
      by_cases heq : idx = k
      · subst heq
        have hBA : B = A := by
          have h1 := hmem_all (B, idx) List.mem_cons_self
          rw [hAlloc] at h1; exact (Option.some.inj h1).symm
        subst hBA
        rw [ite_eq_left ⟨hLo, hHi⟩]
      · have hnot : ¬ (B.base ≤ addr ∧ addr < B.base + B.size) := by
          intro hB
          have h1 := hmem_all (B, idx) List.mem_cons_self
          rcases hDisj idx k B A h1 hAlloc heq with hle | hle <;> omega
        rw [ite_eq_right hnot]
        apply ih (fun p hp => hmem_all p (List.mem_cons_of_mem _ hp))
        rcases List.mem_cons.mp hAk_in with h1 | h2
        · injection h1 with _ h2; exact absurd h2.symm heq
        · exact h2
  apply hfind
  · intro p hp
    obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hp
    rw [List.getElem?_eq_getElem (by omega)]
    simpa using hget.symm
  · have hlt : k < ℓ.allocs.length := (List.getElem?_eq_some_iff.mp hAlloc).1
    have hget : ℓ.allocs[k]'hlt = A := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hAlloc)
    have hmem : (ℓ.allocs[k]'hlt, 0 + k) ∈ ℓ.allocs.zipIdx 0 := by
      have : (ℓ.allocs.zipIdx 0)[k]? = some (ℓ.allocs[k]'hlt, 0 + k) := by
        rw [List.getElem?_zipIdx]; simp [hlt]
      exact List.mem_of_getElem? this
    simpa [hget] using hmem

/-- When `d.V.vars` only has `.param` variables and `d.ext = none`, any global address inside
allocation `k` of an admitted launch `ℓ` locates uniquely to `.heap k (addr - A.base)`. -/
theorem locate_global_alloc {d : KDecoded} {ℓ : KLaunch}
    (hOnlyParams : ∀ v ∈ d.V.vars, v.space = .param)
    (hExt : d.ext = none)
    (hAdm : ℓ.Admits d)
    {k : ℕ} {A : Alloc} (hAlloc : ℓ.allocs[k]? = some A)
    {al addr : ℕ} (hAl : addr % al = 0)
    (hLo : A.base ≤ addr) (hHi : addr < A.base + A.size) :
    ℓ.locate d 0 0 (.sp .global) al addr = some (.heap k (addr - A.base)) := by
  have hvars : d.vars ℓ.dyn = d.V := by
    cases hV : d.V with | mk vs => simp [KDecoded.vars, hExt, hV]
  have hloc_none : (d.vars ℓ.dyn).locateIn ℓ.clusters 0 0 (.sp .global) al addr = none := by
    rw [hvars]; simp only [Vars.locateIn]; unfold Vars.locate
    have hfil : d.V.vars.filter (·.space == .global) = [] := by
      rw [List.filter_eq_nil_iff]; intro v hv; rw [hOnlyParams v hv]; decide
    rw [hfil]; rfl
  unfold KLaunch.locate
  rw [hloc_none]
  dsimp only
  exact allocLoc_at hAdm hAlloc hAl hLo hHi

theorem env_elems_global_alloc {d : KDecoded} {ℓ : KLaunch}
    (hOnlyParams : ∀ v ∈ d.V.vars, v.space = .param)
    (hExt : d.ext = none)
    (hAdm : ℓ.Admits d)
    {k : ℕ} {A : Alloc} (hAlloc : ℓ.allocs[k]? = some A)
    {width addr : ℕ} (hWpos : 0 < width) (hAl : addr % width = 0)
    (hLo : A.base ≤ addr) (hHi : addr + width ≤ A.base + A.size) :
    (ℓ.env d 0 0).elems (.sp .global) width 1 addr =
      some [(List.range width).map fun j => .heap k (addr - A.base + j)] := by
  unfold Env.elems
  have hloc_al : (ℓ.env d 0 0).locate (.sp .global) (width * 1) addr = some (.heap k (addr - A.base)) := by
    rw [Nat.mul_one]
    exact locate_global_alloc hOnlyParams hExt hAdm hAlloc hAl hLo (by omega)
  rw [hloc_al]
  have hmap : ((List.range width).mapM fun j => (ℓ.env d 0 0).locate (.sp .global) 1 (addr + j)) =
      some ((List.range width).map fun j => .heap k (addr - A.base + j)) := by
    have hgen : ∀ (l : List ℕ), (∀ j ∈ l, j < width) →
        (l.mapM fun j => (ℓ.env d 0 0).locate (.sp .global) 1 (addr + j)) =
        some (l.map fun j => .heap k (addr - A.base + j)) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons j js ih =>
        have hj : j < width := hl j List.mem_cons_self
        have h1 : (ℓ.env d 0 0).locate (.sp .global) 1 (addr + j) = some (.heap k (addr - A.base + j)) := by
          have := locate_global_alloc hOnlyParams hExt hAdm hAlloc (addr := addr + j) (Nat.mod_one _) (by omega) (by omega)
          rwa [show addr + j - A.base = addr - A.base + j by omega] at this
        simp [List.mapM_cons, h1, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    exact hgen _ (fun j hj => List.mem_range.mp hj)
  simp [hmap]

/-! ## 5. `abiLaunch` allocation lookup, `.param` addressing, and initial memory lemmas -/

theorem env_elems_param_eq {d : KDecoded} {ℓ : KLaunch}
    (hExt : d.ext = none) (addr : ℕ) :
    (ℓ.env d 0 0).elems (.sp .param) 8 1 addr =
      let loc := fun al a => d.V.locate 0 0 .param al a
      match loc 8 addr with
      | none => none
      | some _ =>
        match (List.range 8).mapM (fun j => loc 1 (addr + j)) with
        | some ls => some [ls]
        | none => none := by
  have hvars : d.vars ℓ.dyn = d.V := by
    cases hV : d.V with | mk vs => simp [KDecoded.vars, hExt, hV]
  have hloc : ∀ al a, (ℓ.env d 0 0).locate (.sp .param) al a = d.V.locate 0 0 .param al a := fun al a => by
    change ℓ.locate d 0 0 (.sp .param) al a = d.V.locate 0 0 .param al a
    simp [KLaunch.locate, hvars, Vars.locateIn]
  unfold Env.elems
  simp only [Nat.mul_one, hloc, List.range_one, List.mapM_cons, List.mapM_nil,
    Bind.bind, Option.bind, Option.pure_def]
  cases d.V.locate 0 0 .param 8 addr with
  | none => rfl
  | some _ =>
    cases ((List.range 8).mapM fun j => d.V.locate 0 0 .param 1 (addr + j)) with
    | none => rfl
    | some ls => rfl

/-- Initial value of parameter `p` byte `j < 8` under `abiLaunch`. -/
theorem prog_init_param_byte' {d : KDecoded} {ℓ : KLaunch}
    {v : String} {pVar : Var} {arg : ℕ}
    (hFind : (d.params.zip ℓ.args).find? (·.1.name == v) = some (pVar, arg))
    (j : ℕ) :
    (ℓ.prog d).init (.byte v none j) = .num (bits arg (8 * j) 8) := by
  change ℓ.init d (.byte v none j) = _
  simp [KLaunch.init, Loc.init, hFind]

theorem abiLaunch_alloc_fixed {numIn numOut : ℕ}
    (params : List UInt64) (inViews : Fin numIn → ByteArray) (coins : ByteArray)
    (outSizes : Fin numOut → ℕ) (scratchBytes : ℕ) (L : PtxHeapLayout numIn numOut)
    (initScratch : ℕ → Option (Fin 256)) (initOut : Fin numOut → ℕ → Option (Fin 256)) :
    let ℓ := abiLaunch singleThreadPtxConfig params inViews coins outSizes scratchBytes L initScratch initOut
    (∃ A, ℓ.allocs[0]? = some A ∧ A.base = L.paramsAddr ∧ A.size = params.length * 8 ∧
      ∀ idx (hidx : idx < params.length) j (_hj : j < 8),
        (ℓ.prog d).init (.heap 0 (8 * idx + j)) = .num (bits (params[idx]'hidx).toNat (8 * j) 8)) ∧
    (∃ A, ℓ.allocs[1]? = some A ∧ A.base = L.inViewsDescAddr ∧ A.size = numIn * 16 ∧
      ∀ i : Fin numIn, ∀ j (_hj : j < 8),
        (ℓ.prog d).init (.heap 1 (16 * i.val + j)) = .num (bits (L.inAddrs i) (8 * j) 8)) ∧
    (∃ A, ℓ.allocs[2]? = some A ∧ A.base = L.outViewsDescAddr ∧ A.size = numOut * 16 ∧
      ∀ j : Fin numOut, ∀ r (_hr : r < 8),
        (ℓ.prog d).init (.heap 2 (16 * j.val + r)) = .num (bits (L.outAddrs j) (8 * r) 8)) ∧
    (∃ A, ℓ.allocs[4]? = some A ∧ A.base = L.coinsAddr ∧ A.size = coins.size ∧
      ∀ off (hoff : off < coins.size),
        (ℓ.prog d).init (.heap 4 off) = .num (coins.data[off]'hoff).toNat) ∧
    (∃ A, ℓ.allocs[5]? = some A ∧ A.base = L.statusAddr ∧ A.size = 4 ∧
      ∀ off (_hoff : off < 4), (ℓ.prog d).init (.heap 5 off) = .num 0) ∧
    (∀ j : Fin numOut, ∃ A, ℓ.allocs[6 + j.val]? = some A ∧ A.base = L.outAddrs j ∧ A.size = outSizes j) := by
  intro ℓ
  have hshift : ∀ (v r : ℕ), (v >>> (8 * r)) % 256 = bits v (8 * r) 8 := fun v r => by
    unfold bits; rw [Nat.shiftRight_eq_div_pow]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨_, rfl, rfl, rfl, fun idx hidx j hj => ?_⟩
    change ℓ.init d (.heap 0 (8 * idx + j)) = _
    simp only [KLaunch.init, Loc.init, ℓ, abiLaunch, List.append_assoc, List.cons_append,
      List.getElem?_cons_zero, Option.bind_some]
    have hdiv : (8 * idx + j) / 8 = idx := by omega
    have hmod : (8 * idx + j) % 8 = j := by omega
    rw [hdiv, hmod, List.getElem?_eq_getElem hidx]
    change Val.num (((params[idx]'hidx).toNat >>> (8 * j)) % 256) = _
    exact congrArg Val.num (hshift _ _)
  · refine ⟨_, rfl, rfl, rfl, fun i j hj => ?_⟩
    change ℓ.init d (.heap 1 (16 * i.val + j)) = _
    simp only [KLaunch.init, Loc.init, ℓ, abiLaunch, List.append_assoc, List.cons_append,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
    have hdiv : (16 * i.val + j) / 16 = i.val := by omega
    have hmod : (16 * i.val + j) % 16 = j := by omega
    simp only [hdiv, hmod, i.isLt, ↓reduceDIte, hj, ↓reduceIte]
    change Val.num ((L.inAddrs i >>> (8 * j)) % 256) = _
    exact congrArg Val.num (hshift _ _)
  · refine ⟨_, rfl, rfl, rfl, fun j r hr => ?_⟩
    change ℓ.init d (.heap 2 (16 * j.val + r)) = _
    simp only [KLaunch.init, Loc.init, ℓ, abiLaunch, List.append_assoc, List.cons_append,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
    have hdiv : (16 * j.val + r) / 16 = j.val := by omega
    have hmod : (16 * j.val + r) % 16 = r := by omega
    simp only [hdiv, hmod, j.isLt, ↓reduceDIte, hr, ↓reduceIte]
    change Val.num ((L.outAddrs j >>> (8 * r)) % 256) = _
    exact congrArg Val.num (hshift _ _)
  · refine ⟨_, rfl, rfl, rfl, fun off hoff => ?_⟩
    change ℓ.init d (.heap 4 off) = _
    simp only [KLaunch.init, Loc.init, ℓ, abiLaunch, List.append_assoc, List.cons_append,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
    change off < coins.data.size at hoff
    change (match (if h : off < coins.data.size then
        some (⟨(coins.data[off]'h).toNat, (coins.data[off]'h).toNat_lt⟩ : Fin 256)
      else (none : Option (Fin 256))) with
      | some (n : Fin 256) => Val.num n.val | none => .leftover) = .num (coins.data[off]'hoff).toNat
    rw [dite_eq_left hoff]
  · refine ⟨_, rfl, rfl, rfl, fun off hoff => ?_⟩
    change ℓ.init d (.heap 5 off) = _
    simp only [KLaunch.init, Loc.init, ℓ, abiLaunch, List.append_assoc, List.cons_append,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, hoff, ↓reduceIte]
    rfl
  · intro j
    simp only [ℓ, abiLaunch]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left, List.getElem?_ofFn,
      j.isLt, ↓reduceDIte]
    exact ⟨_, rfl, rfl, rfl⟩

theorem abiLaunch_alloc_in {numIn numOut : ℕ} {d : KDecoded}
    (params : List UInt64) (inViews : Fin numIn → ByteArray) (coins : ByteArray)
    (outSizes : Fin numOut → ℕ) (inAligns : Fin numIn → ℕ) (outAligns : Fin numOut → ℕ)
    (scratchBytes : ℕ) (L : PtxHeapLayout numIn numOut)
    (hL : AdmissiblePtxLayout params.length (fun i => (inViews i).size) inAligns
      outSizes outAligns scratchBytes coins.size [] L)
    (initScratch : ℕ → Option (Fin 256)) (initOut : Fin numOut → ℕ → Option (Fin 256))
    (i : Fin numIn) :
    let ℓ := abiLaunch singleThreadPtxConfig params inViews coins outSizes scratchBytes L initScratch initOut
    ∃ A, ℓ.allocs[6 + numOut + i.val]? = some A ∧ A.base = L.inAddrs i ∧ A.size = (inViews i).size ∧
      ∀ off (hoff : off < (inViews i).size),
        (ℓ.prog d).init (.heap (6 + numOut + i.val) off) = .num ((inViews i).data[off]'hoff).toNat := by
  intro ℓ
  have hNoAlias : ∀ i' : Fin numIn, ∀ j : Fin numOut,
      ¬ (L.inAddrs i' == L.outAddrs j && (inViews i').size == outSizes j && outSizes j > 0) := by
    intro i' j h
    have hdisj := (hL.in_out_alias i' j).resolve_right (by simp)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    unfold PTX.DisjointRange at hdisj
    rcases hdisj with h1 | h2 <;> omega
  have hall_false : ∀ i' ∈ List.finRange numIn,
      ((List.finRange numOut).any fun j =>
        L.inAddrs i' == L.outAddrs j && (inViews i').size == outSizes j && outSizes j > 0) = false := by
    intro i' _
    rw [List.any_eq_false]
    intro j _; by_contra hne_f; exact hNoAlias i' j hne_f
  have hfm_map : ∀ (l : List (Fin numIn)) (p : Fin numIn → Bool) (f : Fin numIn → Alloc),
      (∀ x ∈ l, p x = false) →
      l.filterMap (fun x => if p x then none else some (f x)) = l.map f := by
    intro l p f hp
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, List.map_cons, hp x List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
      congr 1; exact ih fun y hy => hp y (List.mem_cons_of_mem x hy)
  have hget : ℓ.allocs[6 + numOut + i.val]? = some
      ({ base := L.inAddrs i, size := (inViews i).size,
         init := fun off => if h : off < (inViews i).size then some ((inViews i).data[off]'h).toFin else none } : Alloc) := by
    simp only [ℓ, abiLaunch]
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
      Nat.add_sub_cancel_left]
    rw [hfm_map _ _ _ hall_false, List.getElem?_map,
      List.getElem?_eq_getElem (by simp [i.isLt]), List.getElem_finRange]
    rfl
  refine ⟨_, hget, rfl, rfl, fun off hoff => ?_⟩
  change ℓ.init d (.heap (6 + numOut + i.val) off) = _
  simp only [KLaunch.init, Loc.init, hget, Option.bind_some, dite_eq_left hoff]
  rfl

theorem readU64LE_byte_bits {ba : ByteArray} {off : ℕ} {v : UInt64}
    (hRd : readU64LE ba off = some v) (j : ℕ) (hj : j < 8) :
    off + j < ba.size ∧
    (ba.data[off + j]'(by
      unfold readU64LE at hRd; split_ifs at hRd with h
      omega)).toNat = bits v.toNat (8 * j) 8 := by
  unfold readU64LE at hRd
  split_ifs at hRd with hle
  · injection hRd with hv
    refine ⟨by change off + j < ba.data.size; omega, ?_⟩
    have hlt : ∀ k (hk : k < 8), (ba.data[off + k]'(by omega)).toNat < 256 := fun k hk =>
      (ba.data[off + k]'(by omega)).toNat_lt
    have hstep : ∀ (a : ℕ) (b : UInt8) (s : UInt64) (k : ℕ), s.toNat = k → k ≤ 56 → a < 2 ^ k →
        a ||| (b.toUInt64 <<< s).toNat = a + b.toNat * 2 ^ k := fun a b s k hsk hs ha => by
      subst hsk
      have hmul : b.toNat * 2 ^ s.toNat < 2 ^ 64 :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b.toNat_lt (by positivity)) (by
          have : 256 * 2 ^ s.toNat = 2 ^ (8 + s.toNat) := by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]
          rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega))
      rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (by omega : s.toNat < 64),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmul]
      exact nat_or_mul_two_pow_eq_add ha
    have hvNat : v.toNat =
        (ba.data[off]'(by omega)).toNat +
        (ba.data[off + 1]'(by omega)).toNat * 2 ^ 8 +
        (ba.data[off + 2]'(by omega)).toNat * 2 ^ 16 +
        (ba.data[off + 3]'(by omega)).toNat * 2 ^ 24 +
        (ba.data[off + 4]'(by omega)).toNat * 2 ^ 32 +
        (ba.data[off + 5]'(by omega)).toNat * 2 ^ 40 +
        (ba.data[off + 6]'(by omega)).toNat * 2 ^ 48 +
        (ba.data[off + 7]'(by omega)).toNat * 2 ^ 56 := by
      rw [← hv]; simp only [UInt64.toNat_or]
      have h0 := hlt 0 (by decide); simp only [Nat.add_zero] at h0
      have h1 := hlt 1 (by decide); have h2 := hlt 2 (by decide); have h3 := hlt 3 (by decide)
      have h4 := hlt 4 (by decide); have h5 := hlt 5 (by decide); have h6 := hlt 6 (by decide)
      have h7 := hlt 7 (by decide)
      rw [UInt8.toNat_toUInt64]
      rw [hstep _ _ 8 8 rfl (by decide) (by omega)]
      rw [hstep _ _ 16 16 rfl (by decide) (by omega)]
      rw [hstep _ _ 24 24 rfl (by decide) (by omega)]
      rw [hstep _ _ 32 32 rfl (by decide) (by omega)]
      rw [hstep _ _ 40 40 rfl (by decide) (by omega)]
      rw [hstep _ _ 48 48 rfl (by decide) (by omega)]
      rw [hstep _ _ 56 56 rfl (by decide) (by omega)]
    have h0 := hlt 0 (by decide); simp only [Nat.add_zero] at h0
    have h1 := hlt 1 (by decide); have h2 := hlt 2 (by decide); have h3 := hlt 3 (by decide)
    have h4 := hlt 4 (by decide); have h5 := hlt 5 (by decide); have h6 := hlt 6 (by decide)
    have h7 := hlt 7 (by decide)
    rw [hvNat]; unfold bits
    interval_cases j <;> (try simp only [Nat.add_zero]) <;> omega

theorem val_part_u64_byte (v : ℕ) (hv : v < 2 ^ 64) (j : ℕ) (hj : j < 8) :
    Val.part (.num v) 8 j = some (((UInt64.ofNat v >>> UInt64.ofNat (8 * j)) &&& 0xFF).toUInt8).toNat := by
  have h1 := u64_byte_extract_toNat (UInt64.ofNat v) j hj
  rw [UInt8.toNat_toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv] at h1
  simp only [Val.part, bits, h1]; rfl

/-! ## 6. Composable Single-Thread Trace Builder (`PtxSeg`) -/

/-- Existence of a write in `tr` setting byte `(k, off)` to `b`. -/
def HasWrite (tr : Trace) (k off : ℕ) (b : UInt8) : Prop :=
  ∃ (i : ℕ) (ls : List Loc) (v : ℕ) (idx : ℕ), tr[i]? = some (recWrite ls v) ∧
    ls[idx]? = some (.heap k off) ∧ Val.part (.num v) 8 idx = some b.toNat

theorem HasWrite.append_left {tr1 tr2 : Trace} {k off : ℕ} {b : UInt8}
    (h : HasWrite tr1 k off b) : HasWrite (tr1 ++ tr2) k off b := by
  obtain ⟨i, ls, v, idx, hi, hls, hp⟩ := h
  have hlt : i < tr1.length := (List.getElem?_eq_some_iff.mp hi).1
  exact ⟨i, ls, v, idx, by rw [List.getElem?_append_left hlt]; exact hi, hls, hp⟩

theorem HasWrite.append_right {tr1 tr2 : Trace} {k off : ℕ} {b : UInt8}
    (h : HasWrite tr2 k off b) : HasWrite (tr1 ++ tr2) k off b := by
  obtain ⟨i, ls, v, idx, hi, hls, hp⟩ := h
  exact ⟨tr1.length + i, ls, v, idx, by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hi, hls, hp⟩

/-- Composable single-thread PTX trace segment from `s0` to `s1` with explicit written-location
predicate `written : Loc → Prop`. Stitch straight-line blocks with `PtxSeg.trans` and loops
with `PtxSeg.loop`, then convert to `SingleThreadPtxSpec` with `PtxSeg.toSpec`. -/
structure PtxSeg {T : Type} [Subsingleton T] [Inhabited T]
    (P : Prog T Nat Nat Loc Reg) (numOut : ℕ) (writeLocs : Loc → Prop)
    (s0 s1 : TState Reg) (written : Loc → Prop) where
  tr : Trace
  st : ℕ → TState Reg
  st_zero : st 0 = s0
  st_end : st tr.length = s1
  step_valid : ∀ i (hi : i < tr.length), Valid (P.env default) (st i) (tr[i]'hi) (st (i + 1))
  step_det : ∀ i (hi : i < tr.length) r s', Valid (P.env default) (st i) r s' →
    match tr[i]'hi with
    | ⟨[[.acc ⟨ls, .read .weak .ret (.num v)⟩]], []⟩ =>
      ∃ rv : Val, r = ⟨[[.acc ⟨ls, .read .weak .ret rv⟩]], []⟩ ∧ (rv = .num v → s' = st (i + 1))
    | rec => r = rec ∧ s' = st (i + 1)
  records_ok : ∀ (i : ℕ) (rec : StepOut Loc), tr[i]? = some rec →
    rec = recPure ∨
    rec = recExit ∨
    (∃ ls v, rec = recRead ls v ∧
      (∀ l ∈ ls, Ordinary l ∧ ¬ writeLocs l ∧ ∃ n, P.init l = .num n)) ∨
    (∃ ls v, rec = recWrite ls v ∧
      ls.Nodup ∧
      (∀ l ∈ ls, (∃ k off, l = .heap k off ∧ isWritableAllocIdx numOut k = true) ∧
        writeLocs l ∧ written l))
  no_dup_write : ∀ (i₁ i₂ : ℕ) ls₁ v₁ ls₂ v₂,
    tr[i₁]? = some (recWrite ls₁ v₁) →
    tr[i₂]? = some (recWrite ls₂ v₂) →
    i₁ ≠ i₂ →
    ∀ l, l ∈ ls₁ → l ∉ ls₂
  read_vals : ∀ (i : ℕ) ls v, tr[i]? = some (recRead ls v) →
    v < 2 ^ (8 * ls.length) ∧
    ∀ (j : ℕ) (l : Loc), ls[j]? = some l → P.init l = .num (bits v (8 * j) 8)

section PtxSegOps

variable {T : Type} [Subsingleton T] [Inhabited T]
  {P : Prog T Nat Nat Loc Reg} {numOut : ℕ} {writeLocs : Loc → Prop}

def PtxSeg.nil (s : TState Reg) : PtxSeg P numOut writeLocs s s (fun _ => False) where
  tr := []
  st := fun _ => s
  st_zero := rfl
  st_end := rfl
  step_valid := fun _ hi => (Nat.not_lt_zero _ hi).elim
  step_det := fun _ hi => (Nat.not_lt_zero _ hi).elim
  records_ok := fun _ _ h => by simp at h
  no_dup_write := fun _ _ _ _ _ _ h => by simp at h
  read_vals := fun _ _ _ h => by simp at h

def PtxSeg.weakenWritten {s0 s1 : TState Reg} {w w' : Loc → Prop}
    (seg : PtxSeg P numOut writeLocs s0 s1 w) (himp : ∀ l, w l → w' l) :
    PtxSeg P numOut writeLocs s0 s1 w' where
  tr := seg.tr
  st := seg.st
  st_zero := seg.st_zero
  st_end := seg.st_end
  step_valid := seg.step_valid
  step_det := seg.step_det
  records_ok := fun i rec h => by
    rcases seg.records_ok i rec h with h0 | h0 | h0 | ⟨ls, v, rfl, hnd, hok⟩
    · exact .inl h0
    · exact .inr (.inl h0)
    · exact .inr (.inr (.inl h0))
    · exact .inr (.inr (.inr ⟨ls, v, rfl, hnd, fun l hl =>
        ⟨(hok l hl).1, (hok l hl).2.1, himp l (hok l hl).2.2⟩⟩))
  no_dup_write := seg.no_dup_write
  read_vals := seg.read_vals

def PtxSeg.trans {s0 s1 s2 : TState Reg} {w1 w2 : Loc → Prop}
    (seg1 : PtxSeg P numOut writeLocs s0 s1 w1)
    (seg2 : PtxSeg P numOut writeLocs s1 s2 w2)
    (hDisj : ∀ l, w1 l → ¬ w2 l) :
    PtxSeg P numOut writeLocs s0 s2 (fun l => w1 l ∨ w2 l) where
  tr := seg1.tr ++ seg2.tr
  st := fun i => if i < seg1.tr.length then seg1.st i else seg2.st (i - seg1.tr.length)
  st_zero := by
    by_cases h : 0 < seg1.tr.length
    · rw [ite_eq_left h]; exact seg1.st_zero
    · rw [ite_eq_right h, Nat.zero_sub, seg2.st_zero]
      have h0 : seg1.tr.length = 0 := by omega
      rw [← seg1.st_end, h0, seg1.st_zero]
  st_end := by
    rw [List.length_append, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    exact seg2.st_end
  step_valid := fun i hi => by
    rw [List.length_append] at hi
    by_cases h1 : i < seg1.tr.length
    · rw [ite_eq_left h1, List.getElem_append_left h1]
      by_cases h2 : i + 1 < seg1.tr.length
      · rw [ite_eq_left h2]; exact seg1.step_valid i h1
      · have heq : i + 1 = seg1.tr.length := by omega
        have hst1 : seg1.st (i + 1) = s1 := by rw [heq]; exact seg1.st_end
        rw [ite_eq_right h2, heq, Nat.sub_self, seg2.st_zero]
        simpa [hst1] using seg1.step_valid i h1
    · rw [ite_eq_right h1, ite_eq_right (by omega), List.getElem_append_right (by omega)]
      have hsub : i + 1 - seg1.tr.length = (i - seg1.tr.length) + 1 := by omega
      rw [hsub]
      exact seg2.step_valid (i - seg1.tr.length) (by omega)
  step_det := fun i hi r s' hv => by
    rw [List.length_append] at hi
    by_cases h1 : i < seg1.tr.length
    · rw [ite_eq_left h1] at hv
      rw [List.getElem_append_left h1]
      have hd := seg1.step_det i h1 r s' hv
      have hnext : (if i + 1 < seg1.tr.length then seg1.st (i + 1) else seg2.st (i + 1 - seg1.tr.length)) =
          seg1.st (i + 1) := by
        by_cases h2 : i + 1 < seg1.tr.length
        · rw [ite_eq_left h2]
        · have heq : i + 1 = seg1.tr.length := by omega
          rw [ite_eq_right h2, heq, Nat.sub_self, seg2.st_zero]
          exact seg1.st_end.symm
      rw [hnext]; exact hd
    · rw [ite_eq_right h1] at hv
      rw [List.getElem_append_right (by omega), ite_eq_right (by omega),
        show i + 1 - seg1.tr.length = (i - seg1.tr.length) + 1 by omega]
      exact seg2.step_det (i - seg1.tr.length) (by omega) r s' hv
  records_ok := fun i rec h => by
    by_cases h1 : i < seg1.tr.length
    · rw [List.getElem?_append_left h1] at h
      rcases seg1.records_ok i rec h with h0 | h0 | h0 | ⟨ls, v, rfl, hnd, hok⟩
      · exact .inl h0
      · exact .inr (.inl h0)
      · exact .inr (.inr (.inl h0))
      · exact .inr (.inr (.inr ⟨ls, v, rfl, hnd, fun l hl =>
          ⟨(hok l hl).1, (hok l hl).2.1, .inl (hok l hl).2.2⟩⟩))
    · rw [List.getElem?_append_right (by omega)] at h
      rcases seg2.records_ok (i - seg1.tr.length) rec h with h0 | h0 | h0 | ⟨ls, v, rfl, hnd, hok⟩
      · exact .inl h0
      · exact .inr (.inl h0)
      · exact .inr (.inr (.inl h0))
      · exact .inr (.inr (.inr ⟨ls, v, rfl, hnd, fun l hl =>
          ⟨(hok l hl).1, (hok l hl).2.1, .inr (hok l hl).2.2⟩⟩))
  no_dup_write := fun i₁ i₂ ls₁ v₁ ls₂ v₂ h₁ h₂ hne l hl₁ hl₂ => by
    by_cases c1 : i₁ < seg1.tr.length <;> by_cases c2 : i₂ < seg1.tr.length
    · rw [List.getElem?_append_left c1] at h₁
      rw [List.getElem?_append_left c2] at h₂
      exact seg1.no_dup_write i₁ i₂ ls₁ v₁ ls₂ v₂ h₁ h₂ hne l hl₁ hl₂
    · rw [List.getElem?_append_left c1] at h₁
      rw [List.getElem?_append_right (by omega)] at h₂
      rcases seg1.records_ok i₁ _ h₁ with h0 | h0 | ⟨_, _, h0, _⟩ | ⟨ls₁', _, h0, _, hok1⟩
      · cases h0
      · cases h0
      · cases h0
      · rcases seg2.records_ok _ _ h₂ with h0' | h0' | ⟨_, _, h0', _⟩ | ⟨ls₂', _, h0', _, hok2⟩
        · cases h0'
        · cases h0'
        · cases h0'
        · cases h0; cases h0'
          exact hDisj l (hok1 l hl₁).2.2 (hok2 l hl₂).2.2
    · rw [List.getElem?_append_right (by omega)] at h₁
      rw [List.getElem?_append_left c2] at h₂
      rcases seg2.records_ok _ _ h₁ with h0 | h0 | ⟨_, _, h0, _⟩ | ⟨ls₁', _, h0, _, hok1⟩
      · cases h0
      · cases h0
      · cases h0
      · rcases seg1.records_ok i₂ _ h₂ with h0' | h0' | ⟨_, _, h0', _⟩ | ⟨ls₂', _, h0', _, hok2⟩
        · cases h0'
        · cases h0'
        · cases h0'
        · cases h0; cases h0'
          exact hDisj l (hok2 l hl₂).2.2 (hok1 l hl₁).2.2
    · rw [List.getElem?_append_right (by omega)] at h₁
      rw [List.getElem?_append_right (by omega)] at h₂
      exact seg2.no_dup_write _ _ ls₁ v₁ ls₂ v₂ h₁ h₂ (by omega) l hl₁ hl₂
  read_vals := fun i ls v h => by
    by_cases h1 : i < seg1.tr.length
    · rw [List.getElem?_append_left h1] at h; exact seg1.read_vals i ls v h
    · rw [List.getElem?_append_right (by omega)] at h; exact seg2.read_vals _ ls v h

/-- Single pure step (`recPure`: ALU or branch). -/
def PtxSeg.singlePure {s0 s1 : TState Reg}
    (hv : Valid (P.env default) s0 recPure s1)
    (hd : ∀ r s', Valid (P.env default) s0 r s' → r = recPure ∧ s' = s1) :
    PtxSeg P numOut writeLocs s0 s1 (fun _ => False) where
  tr := [recPure]
  st := fun i => if i = 0 then s0 else s1
  st_zero := rfl
  st_end := rfl
  step_valid := fun i hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact hv
  step_det := fun i hi r s' h => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact hd r s' h
  records_ok := fun i rec h => by
    cases i with
    | zero => simp at h; subst h; exact .inl rfl
    | succ _ => simp at h
  no_dup_write := fun i _ _ _ _ _ h => by
    cases i with
    | zero => simp [recPure, recWrite] at h
    | succ _ => simp at h
  read_vals := fun i _ _ h => by
    cases i with
    | zero => simp [recPure, recRead] at h
    | succ _ => simp at h

/-- Single exit step (`recExit`). -/
def PtxSeg.singleExit {s0 s1 : TState Reg}
    (hv : Valid (P.env default) s0 recExit s1)
    (hd : ∀ r s', Valid (P.env default) s0 r s' → r = recExit ∧ s' = s1) :
    PtxSeg P numOut writeLocs s0 s1 (fun _ => False) where
  tr := [recExit]
  st := fun i => if i = 0 then s0 else s1
  st_zero := rfl
  st_end := rfl
  step_valid := fun i hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact hv
  step_det := fun i hi r s' h => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact hd r s' h
  records_ok := fun i rec h => by
    cases i with
    | zero => simp at h; subst h; exact .inr (.inl rfl)
    | succ _ => simp at h
  no_dup_write := fun i _ _ _ _ _ h => by
    cases i with
    | zero => simp [recExit, recWrite] at h
    | succ _ => simp at h
  read_vals := fun i _ _ h => by
    cases i with
    | zero => simp [recExit, recRead] at h
    | succ _ => simp at h

/-- Single read step (`recRead ls v`). -/
def PtxSeg.singleRead {s0 s1 : TState Reg} {ls : List Loc} {v : ℕ}
    (hv : Valid (P.env default) s0 (recRead ls v) s1)
    (hd : ∀ r s', Valid (P.env default) s0 r s' →
      ∃ rv : Val, r = ⟨[[.acc ⟨ls, .read .weak .ret rv⟩]], []⟩ ∧ (rv = .num v → s' = s1))
    (hOrd : ∀ l ∈ ls, Ordinary l ∧ ¬ writeLocs l)
    (hVlt : v < 2 ^ (8 * ls.length))
    (hInit : ∀ (j : ℕ) (l : Loc), ls[j]? = some l → P.init l = .num (bits v (8 * j) 8)) :
    PtxSeg P numOut writeLocs s0 s1 (fun _ => False) where
  tr := [recRead ls v]
  st := fun i => if i = 0 then s0 else s1
  st_zero := rfl
  st_end := rfl
  step_valid := fun i hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact hv
  step_det := fun i hi r s' h => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact hd r s' h
  records_ok := fun i rec h => by
    cases i with
    | zero =>
      simp at h; subst h
      refine .inr (.inr (.inl ⟨ls, v, rfl, fun l hl => ?_⟩))
      obtain ⟨j, hjl, hjget⟩ := List.getElem_of_mem hl
      exact ⟨(hOrd l hl).1, (hOrd l hl).2, bits v (8 * j) 8,
        hInit j l (by rw [List.getElem?_eq_getElem hjl, hjget])⟩
    | succ _ => simp at h
  no_dup_write := fun i _ _ _ _ _ h => by
    cases i with
    | zero => simp [recRead, recWrite] at h
    | succ _ => simp at h
  read_vals := fun i ls' v' h => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      cases h
      exact ⟨hVlt, hInit⟩
    | succ _ => simp at h

/-- Single write step (`recWrite ls v`) writing to heap allocation `k` at `[off, off + width)`. -/
def PtxSeg.singleWrite {s0 s1 : TState Reg} {k off width v : ℕ}
    (hWr : isWritableAllocIdx numOut k = true)
    (hInWr : ∀ j < width, writeLocs (.heap k (off + j)))
    (hv : Valid (P.env default) s0 (recWrite ((List.range width).map fun j => .heap k (off + j)) v) s1)
    (hd : ∀ r s', Valid (P.env default) s0 r s' →
      r = recWrite ((List.range width).map fun j => .heap k (off + j)) v ∧ s' = s1) :
    PtxSeg P numOut writeLocs s0 s1 (fun l => ∃ j < width, l = .heap k (off + j)) where
  tr := [recWrite ((List.range width).map fun j => .heap k (off + j)) v]
  st := fun i => if i = 0 then s0 else s1
  st_zero := rfl
  st_end := rfl
  step_valid := fun i hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact hv
  step_det := fun i hi r s' h => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact hd r s' h
  records_ok := fun i rec h => by
    cases i with
    | zero =>
      simp at h; subst h
      refine .inr (.inr (.inr ⟨_, v, rfl, ?_, fun l hl => ?_⟩))
      · rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro a _ b _ heq; injection heq with _ ho; omega
      · rcases List.mem_map.mp hl with ⟨j, hj, rfl⟩
        have hjw : j < width := List.mem_range.mp hj
        exact ⟨⟨k, off + j, rfl, hWr⟩, hInWr j hjw, j, hjw, rfl⟩
    | succ _ => simp at h
  no_dup_write := fun i₁ i₂ _ _ _ _ h₁ h₂ hne => by
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero => exact (hne rfl).elim
      | succ _ => simp at h₂
    | succ _ => simp at h₁
  read_vals := fun i _ _ h => by
    cases i with
    | zero => simp [recWrite, recRead] at h
    | succ _ => simp at h

/-- Loop combinator: stitch `n` iterations `0 .. n - 1` with pairwise-disjoint written sets. -/
def PtxSeg.loop (S : ℕ → TState Reg) (W : ℕ → Loc → Prop)
    (step : ∀ k, k < n → PtxSeg P numOut writeLocs (S k) (S (k + 1)) (W k))
    (hDisj : ∀ k₁ k₂, k₁ < n → k₂ < n → k₁ ≠ k₂ → ∀ l, W k₁ l → ¬ W k₂ l) :
    ∀ m (_hm : m ≤ n), PtxSeg P numOut writeLocs (S 0) (S m) (fun l => ∃ k < m, W k l)
  | 0, _ => (PtxSeg.nil (S 0)).weakenWritten (fun _ h => h.elim)
  | m + 1, hm =>
    let prev := PtxSeg.loop S W step hDisj m (Nat.le_of_succ_le hm)
    let cur := step m hm
    (prev.trans cur (fun l ⟨k, hkm, hWk⟩ hWm => hDisj k m (by omega) hm (by omega) l hWk hWm)).weakenWritten
      (fun l h => by rcases h with ⟨k, hkm, hWk⟩ | hWm; exact ⟨k, by omega, hWk⟩; exact ⟨m, Nat.lt_succ_self m, hWm⟩)

theorem PtxSeg.loop_hasWrite (S : ℕ → TState Reg) (W : ℕ → Loc → Prop)
    (step : ∀ k, k < n → PtxSeg P numOut writeLocs (S k) (S (k + 1)) (W k))
    (hDisj : ∀ k₁ k₂, k₁ < n → k₂ < n → k₁ ≠ k₂ → ∀ l, W k₁ l → ¬ W k₂ l)
    {m : ℕ} (hm : m ≤ n) {k : ℕ} (hk : k < m) {alloc off : ℕ} {b : UInt8}
    (hw : HasWrite (step k (by omega)).tr alloc off b) :
    HasWrite (PtxSeg.loop S W step hDisj m hm).tr alloc off b := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k < m
    · exact HasWrite.append_left (ih (Nat.le_of_succ_le hm) hkm hw)
    · have heq : k = m := by omega
      subst heq
      exact HasWrite.append_right hw

/-- Convert a complete `PtxSeg` ending at an `Exited` state into `SingleThreadPtxSpec`. -/
def PtxSeg.toSpec {sEnd : TState Reg} {written : Loc → Prop}
    {outSizes : Fin numOut → ℕ} {status : UInt32} {outViews : Fin numOut → ByteArray}
    (seg : PtxSeg P numOut writeLocs (P.env default).start sEnd written)
    (hSimple : bodyIsSimple (P.env default).code = true)
    (hExited : sEnd.pc = (P.env default).code.length)
    (hStatus : ∀ k : Fin 4,
      let b := ((status >>> UInt32.ofNat (8 * k.val)) &&& 0xFF).toUInt8
      HasWrite seg.tr 5 k.val b ∨ (¬ writeLocs (.heap 5 k.val) ∧ P.init (.heap 5 k.val) = .num b.toNat))
    (hOut : ∀ j : Fin numOut, ∃ hsz : (outViews j).size = outSizes j,
      ∀ off (hoff : off < outSizes j),
        let b := (outViews j).data[off]'(by change (outViews j).data.size = outSizes j at hsz; omega)
        HasWrite seg.tr (6 + j.val) off b ∨
        (¬ writeLocs (.heap (6 + j.val) off) ∧ P.init (.heap (6 + j.val) off) = .num b.toNat))
    (hInit : ∀ l, (P.init l).owed = false ∧ (Ordinary l → (P.init l).obj = false))
    (hSpace : ∀ l, Ordinary l → P.space l ≠ .shared ∧ P.space l ≠ .tmem) :
    SingleThreadPtxSpec P numOut outSizes status outViews where
  writeLocs := writeLocs
  tr := seg.tr
  st := seg.st
  st_zero := seg.st_zero
  step_valid := seg.step_valid
  step_det := seg.step_det
  end_exited := (ptx_end_exited (seg.st_end.symm ▸ hExited)).1
  end_no_step := (ptx_end_exited (seg.st_end.symm ▸ hExited)).2
  no_blocks_any := no_blocks_of_bodyIsSimple hSimple
  trace_ok := {
    records_ok := fun i rec h => by
      rcases seg.records_ok i rec h with h0 | h0 | h0 | ⟨ls, v, rfl, hnd, hok⟩
      · exact .inl h0
      · exact .inr (.inl h0)
      · exact .inr (.inr (.inl h0))
      · exact .inr (.inr (.inr ⟨ls, v, rfl, hnd, fun l hl => ⟨(hok l hl).1, (hok l hl).2.1⟩⟩))
    no_dup_write := seg.no_dup_write
  }
  read_vals := seg.read_vals
  status_ok := hStatus
  out_ok := hOut
  init_ok := hInit
  space_ok := hSpace

end PtxSegOps

end PtxSym
