import Front.Prog

namespace ExpLUT
open Lachesis Lachesis.Front
abbrev Code := List (Guard Reg × Instr Reg)
abbrev E := Env Reg Loc
abbrev S := TState Reg
abbrev B : Nat := 2^64

/-- Ordered observable word accesses. Values are numeric, in little-endian byte order. -/
inductive Access where
  | read (sp : Win) (k addr value : Nat)
  | readPair (sp : Win) (k addr x y : Nat)
  | localWord (addr x : Nat)
  | localPair (k addr x y : Nat)
  | write (addr value : Nat)
  | write32 (addr value : Nat)
  | write8 (addr value : Nat)

def Access.backed (e : E) : Access → Prop
  | .read sp k a x => x < 2^(8*k) ∧ ∃ ls, e.elems sp k 1 a = some [ls]
  | .readPair sp k a x y => x < 2^(8*k) ∧ y < 2^(8*k) ∧
      ∃ ls rs, e.elems sp k 2 a = some [ls,rs]
  | .localWord a _ => ∃ ls, e.elems (.sp .local) 8 1 a = some [ls]
  | .localPair k a _ _ => ∃ ls rs, e.elems (.sp .local) k 2 a = some [ls,rs]
  | .write a _ => ∃ ls, e.elems (.sp .global) 8 1 a = some [ls]
  | .write32 a _ => ∃ ls, e.elems (.sp .global) 4 1 a = some [ls]
  | .write8 a _ => ∃ ls, e.elems (.sp .global) 1 1 a = some [ls]

def locations (e : E) (sp : Win) (k a : Nat) :=
  ((e.elems sp k 1 a).getD []).headD []

/-- Vector operations resolve both components as a single aligned access. -/
def pairLocations (e : E) (sp : Win) (k a : Nat) :=
  (e.elems sp k 2 a).getD []

def Access.record (e : E) : Access → StepOut Loc
  | .read sp k a x =>
    ⟨[[.acc ⟨locations e sp k a, .read .weak .ret (.num x)⟩]], []⟩
  | .readPair sp k a x y =>
    ⟨[((pairLocations e sp k a).zip [x,y]).map fun (ls,v) =>
      .acc ⟨ls, .read .weak .ret (.num v)⟩], []⟩
  | .localWord a x =>
    ⟨[[.acc ⟨locations e (.sp .local) 8 a, .write .weak x⟩]], []⟩
  | .localPair k a x y =>
    ⟨[((pairLocations e (.sp .local) k a).zip [x,y]).map fun (ls,v) =>
      .acc ⟨ls, .write .weak v⟩], []⟩
  | .write a x =>
    ⟨[[.acc ⟨locations e (.sp .global) 8 a, .write .weak x⟩]], []⟩
  | .write32 a x =>
    ⟨[[.acc ⟨locations e (.sp .global) 4 a, .write .weak x⟩]], []⟩
  | .write8 a x =>
    ⟨[[.acc ⟨locations e (.sp .global) 1 a, .write .weak x⟩]], []⟩

def quiet : StepOut Loc := ⟨[], []⟩
def done : StepOut Loc := ⟨[[.exit]], []⟩

/-- All choices agree. Only a read has an external input, specified by its read record. -/
def Forced (e : E) (s : S) (r : StepOut Loc) (t : S) (input : Prop) : Prop :=
  ∀ r' t', Valid e s r' t' → (input → r' = r) → r' = r ∧ t' = t

def Access.input : Access → Prop
  | .read .. | .readPair .. => True
  | .localWord .. | .localPair .. => False
  | .write .. => False
  | .write32 .. => False
  | .write8 .. => False

/-- One fault-free Valid step per instruction. Silent steps are hidden from the memory trace. -/
inductive Path (e : E) (cut : S → Prop) : S → List Access → Prop
  | reached {s} : s.fault = false → cut s → Path e cut s []
  | stop {s t} : cut = (fun _ => False) → s.fault = false → Valid e s done t → t.pc = e.code.length →
      t.fault = false → Forced e s done t False → Path e cut s []
  | jump {s t tr} : s.fault = false → Valid e s quiet t →
      Forced e s quiet t False → Path e cut t tr → Path e cut s tr
  | silent {s t tr} : s.fault = false → Valid e s quiet t → t.pc = s.pc + 1 →
      Forced e s quiet t False → Path e cut t tr → Path e cut s tr
  | access {s t tr a} : s.fault = false → Valid e s (Access.record e a) t →
      t.pc = s.pc + 1 → Forced e s (Access.record e a) t a.input →
      Path e cut t tr → Path e cut s (a :: tr)

abbrev Progress (e : E) := Path e (fun _ => False)

def Refines (body : Code) (tr : List Access) : Prop :=
  ∀ e : E, e.code = body → e.entry = 0 → (∀ a ∈ tr, Access.backed e a) →
    Progress e e.start tr

/-- Certificates use only the model operand reader and integer ALU. An open ALU result
is disallowed even when the particular answer would be a permitted choice. -/
inductive Cert (e : E) (cut : S → Prop) : S → Code → List Access → Prop
  | reached {s tail} : cut s → Cert e cut s tail []
  | stop {s tail} : cut = (fun _ => False) → Cert e cut s ((none, .exit) :: tail) []
  | early {s p n tail} : cut = (fun _ => False) → s.regs p = some 1 →
      e.code[n]? = some (none,.exit) →
      Cert e cut s ((some (p,true), .bra n) :: tail) []
  | skip {s p n tail tr} : s.regs p = some 0 →
      Cert e cut s.adv tail tr →
      Cert e cut s ((some (p,true), .bra n) :: tail) tr
  | take {s p n tail tr} : s.regs p = some 1 →
      Cert e cut {s with pc := n} (e.code.drop n) tr →
      Cert e cut s ((some (p,true), .bra n) :: tail) tr
  | goto {s n tail tr} :
      Cert e cut {s with pc := n} (e.code.drop n) tr →
      Cert e cut s ((none, .bra n) :: tail) tr
  | alu {s o d srcs tail tr} (xs : List Nat) :
      srcs.mapM (TState.val e s) = some xs →
      srcs.length = o.arity → o.unspec xs = none →
      Cert e cut (s.set d (o.apply xs)).adv tail tr →
      Cert e cut s ((none, .alu o d srcs) :: tail) tr
  | load {s sp k d a tail x n tr} :
      s.val e a = some n → Cert e cut (s.set d x).adv tail tr →
      Cert e cut s ((none, .ld .weak sp k [d] a) :: tail) (.read sp k n x :: tr)
  | loadPair {s sp k d f a tail x y n tr} :
      s.val e a = some n → Cert e cut ((s.set d x).set f y).adv tail tr →
      Cert e cut s ((none, .ld .weak sp k [d,f] a) :: tail) (.readPair sp k n x y :: tr)
  | localWord {s a v tail n tr} (x : Nat) :
      s.val e a = some n → s.val e v = some x → Cert e cut s.adv tail tr →
      Cert e cut s ((none, .st .weak (.sp .local) 8 a [v]) :: tail) (.localWord n (x % B) :: tr)
  | localPair {s a v w k tail n tr} (x y : Nat) :
      s.val e a = some n → s.val e v = some x → s.val e w = some y → Cert e cut s.adv tail tr →
      Cert e cut s ((none, .st .weak (.sp .local) k a [v,w]) :: tail)
        (.localPair k n (x % 2^(8*k)) (y % 2^(8*k)) :: tr)
  | store {s a v tail n tr} (x : Nat) :
      s.val e a = some n → s.val e v = some x → Cert e cut s.adv tail tr →
      Cert e cut s ((none, .st .weak (.sp .global) 8 a [v]) :: tail) (.write n (x % B) :: tr)
  | store32 {s a v tail n tr} (x : Nat) :
      s.val e a = some n → s.val e v = some x → Cert e cut s.adv tail tr →
      Cert e cut s ((none, .st .weak (.sp .global) 4 a [v]) :: tail) (.write32 n (x % 2^32) :: tr)
  | store8 {s a v tail n tr} (x : Nat) :
      s.val e a = some n → s.val e v = some x → Cert e cut s.adv tail tr →
      Cert e cut s ((none, .st .weak (.sp .global) 1 a [v]) :: tail) (.write8 n (x % 2^8) :: tr)

private theorem fetch {e : E} {s : S} {i tail}
    (h : e.code.drop s.pc = (none, i) :: tail) :
    e.code[s.pc]? = some (none, i) ∧ e.code.drop (s.pc+1) = tail := by
  constructor
  · simpa using congrArg List.head? h
  · rw [← List.drop_drop, h]; rfl

private theorem valid {e : E} {s t : S} {r i} (h : e.code[s.pc]? = some (none, i))
    (hf : s.fault = false) (c : Choice i) (hc : Instr.step e s i c = some (r,t)) :
    Valid e s r t := by
  unfold Valid
  rw [h]
  exact ⟨c, by simp [step, hf, Guard.eval, hc]⟩

private theorem choice {e : E} {s t : S} {r i} (h : e.code[s.pc]? = some (none, i))
    (hf : s.fault = false) (v : Valid e s r t) :
    ∃ c : Choice i, Instr.step e s i c = some (r,t) := by
  unfold Valid at v
  rw [h] at v
  obtain ⟨c,hc⟩ := v
  exact ⟨c, by simpa [step, hf, Guard.eval] using hc⟩

theorem segmentCert {e : E} {s : S} {body tr cut} (cert : Cert e cut s body tr)
    (pc : e.code.drop s.pc = body) (hf : s.fault = false)
    (ok : ∀ a ∈ tr, Access.backed e a) : Path e cut s tr := by
  induction cert with
  | reached h => exact .reached hf h
  | @stop s tail closed =>
    refine .stop (t := {s with pc := e.code.length}) closed hf (valid (fetch pc).1 hf () rfl) rfl hf ?_
    intro r t v _
    obtain ⟨c,h⟩ := choice (fetch pc).1 hf v
    simpa [Instr.step, done, eq_comm] using h
  | @early s p n tail closed hp hend =>
    have hpc : e.code[s.pc]? = some (some (p,true), .bra n) := by
      simpa using congrArg List.head? pc
    let t := {s with pc := n}
    have he : e.code[t.pc]? = some (none, .exit) := hend
    refine .jump (t := t) hf ?_ ?_ (.stop (t := {t with pc := e.code.length})
      closed hf (valid he hf () rfl) rfl hf ?_)
    · unfold Valid
      rw [hpc]
      exact ⟨(), by simp [step, hf, Guard.eval, TState.val, hp, Instr.step, quiet, t]⟩
    · intro r u v _
      unfold Valid at v
      rw [hpc] at v
      obtain ⟨c,h⟩ := v
      simpa [step, hf, Guard.eval, TState.val, hp, Instr.step, quiet, t, eq_comm] using h
    · intro r u v _
      obtain ⟨c,h⟩ := choice he hf v
      simpa [Instr.step, done, eq_comm] using h
  | @goto s n tail tr _ ih =>
    refine .jump hf (valid (fetch pc).1 hf () rfl) ?_ (ih rfl hf ok)
    intro r t v _
    obtain ⟨c,h⟩ := choice (fetch pc).1 hf v
    simpa [Instr.step, quiet, eq_comm] using h
  | @take s p n tail tr hp _ ih =>
    have hpc : e.code[s.pc]? = some (some (p,true), .bra n) := by
      simpa using congrArg List.head? pc
    refine .jump hf ?_ ?_ (ih rfl hf ok)
    · unfold Valid
      rw [hpc]
      exact ⟨(), by simp [step, hf, Guard.eval, TState.val, hp, Instr.step, quiet]⟩
    · intro r u v _
      unfold Valid at v
      rw [hpc] at v
      obtain ⟨c,h⟩ := v
      simpa [step, hf, Guard.eval, TState.val, hp, Instr.step, quiet, eq_comm] using h
  | @skip s p n tail tr hp _ ih =>
    have hpc : e.code[s.pc]? = some (some (p,true), .bra n) := by
      simpa using congrArg List.head? pc
    have hd : e.code.drop s.adv.pc = tail := by
      change e.code.drop (s.pc+1) = _
      rw [← List.drop_drop, pc]; rfl
    refine .silent (t := s.adv) hf ?_ rfl ?_ (ih hd hf ok)
    · unfold Valid
      rw [hpc]
      exact ⟨(), by simp [step, hf, Guard.eval, TState.val, hp, quiet]⟩
    · intro r u v _
      unfold Valid at v
      rw [hpc] at v
      obtain ⟨c,h⟩ := v
      simpa [step, hf, Guard.eval, TState.val, hp, quiet, eq_comm] using h
  | @alu s o d srcs tail tr xs hr ha hu _ ih =>
    refine .silent (t := (s.set d (o.apply xs)).adv) hf
      (valid (fetch pc).1 hf (o.apply xs) ?_) rfl ?_ (ih (fetch pc).2 hf ok)
    · simp [Instr.step, hr, ha, AluOp.gives, hu, quiet]
    intro r t v _
    obtain ⟨c,h⟩ := choice (fetch pc).1 hf v
    change Nat at c
    by_cases hc : c = o.apply xs
    · subst c
      simp [Instr.step, hr, ha, AluOp.gives, hu] at h
      exact ⟨h.1.symm, h.2.symm⟩
    · simp [Instr.step, hr, ha, AluOp.gives, hu, hc] at h
  | @load s sp k d a tail x n tr hr _ ih =>
    obtain ⟨hx, ls, he⟩ := ok _ List.mem_cons_self
    refine .access (t := (s.set d x).adv) hf
      (valid (fetch pc).1 hf [(.num x,x)] ?_) rfl ?_
      (ih (fetch pc).2 hf (fun _ h => ok _ (List.mem_cons_of_mem _ h)))
    · simp [Instr.step, loadStep, hr, he, Loaded, Nat.mod_eq_of_lt hx,
        Access.record, locations]
    intro r t v hin
    obtain ⟨cs,h⟩ := choice (fetch pc).1 hf v
    have er := hin trivial
    refine ⟨er, ?_⟩
    rw [er] at h
    change List (Val × Nat) at cs
    rcases cs with _ | ⟨⟨u,m⟩, _ | ⟨z,zs⟩⟩
    · simp [Instr.step, loadStep, hr] at h
    · by_cases hl : Loaded k u m
      · simp [Instr.step, loadStep, hr, he, hl, Access.record, locations] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [Loaded, Nat.mod_eq_of_lt hx] at hl
        rw [hl]
      · simp [Instr.step, loadStep, hr, hl] at h
    · simp [Instr.step, loadStep, hr] at h
  | @loadPair s sp k d f a tail x y n tr hr _ ih =>
    obtain ⟨hx, hy, ls, rs, he⟩ := ok _ List.mem_cons_self
    refine .access (t := ((s.set d x).set f y).adv) hf
      (valid (fetch pc).1 hf [(.num x,x),(.num y,y)] ?_) rfl ?_
      (ih (fetch pc).2 hf (fun _ h => ok _ (List.mem_cons_of_mem _ h)))
    · simp [Instr.step, loadStep, hr, he, Loaded, Nat.mod_eq_of_lt hx,
        Nat.mod_eq_of_lt hy, Access.record, pairLocations]
    intro r t v hin
    obtain ⟨cs,h⟩ := choice (fetch pc).1 hf v
    have er := hin trivial
    refine ⟨er, ?_⟩
    rw [er] at h
    change List (Val × Nat) at cs
    rcases cs with _ | ⟨⟨u,m⟩, _ | ⟨⟨v,n⟩, _ | ⟨z,zs⟩⟩⟩
    · simp [Instr.step, loadStep, hr] at h
    · simp [Instr.step, loadStep, hr] at h
    · by_cases hu : Loaded k u m
      · by_cases hv : Loaded k v n
        · simp [Instr.step, loadStep, hr, he, hu, hv, Access.record, pairLocations] at h
          obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
          simp [Loaded, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hu hv
          rw [hu,hv]
        · simp [Instr.step, loadStep, hr, hv] at h
      · simp [Instr.step, loadStep, hr, hu] at h
    · simp [Instr.step, loadStep, hr] at h
  | @localPair s a v w k tail n tr x y hr hv hw _ ih =>
    obtain ⟨ls,rs,he⟩ := ok _ List.mem_cons_self
    refine .access (t := s.adv) hf (valid (fetch pc).1 hf () ?_) rfl ?_
      (ih (fetch pc).2 hf (fun _ h => ok _ (List.mem_cons_of_mem _ h)))
    · simp [Instr.step, hr, he, hv, hw, Access.record, pairLocations]
    intro r t v' _
    obtain ⟨c,h⟩ := choice (fetch pc).1 hf v'
    simpa [Instr.step, hr, he, hv, hw, Access.record, pairLocations, eq_comm] using h
  | @localWord s a v tail n tr x hr hv _ ih
  | @store s a v tail n tr x hr hv _ ih
  | @store32 s a v tail n tr x hr hv _ ih
  | @store8 s a v tail n tr x hr hv _ ih =>
    obtain ⟨ls, he⟩ := ok _ List.mem_cons_self
    refine .access (t := s.adv) hf (valid (fetch pc).1 hf () ?_) rfl ?_
      (ih (fetch pc).2 hf (fun _ h => ok _ (List.mem_cons_of_mem _ h)))
    · simp [Instr.step, hr, he, hv, Access.record, locations, B]
    intro r t v' _
    obtain ⟨c,h⟩ := choice (fetch pc).1 hf v'
    simpa [Instr.step, hr, he, hv, Access.record, locations, B, eq_comm] using h

theorem prefixCert {e : E} {cut body tr} (cert : Cert e cut e.start body tr)
    (hb : e.code = body) (he : e.entry = 0) (ok : ∀ a ∈ tr, Access.backed e a) :
    Path e cut e.start tr :=
  segmentCert cert (by simp [Env.start, he, hb]) rfl ok

theorem refineCert {body tr} (cert : ∀ e, Cert e (fun _ => False) e.start body tr) : Refines body tr := by
  intro e hb he ok
  exact segmentCert (cert e) (by simp [Env.start, he, hb]) rfl ok

/-- A nonempty cut cannot be a terminal exit. Append a forced continuation. -/
theorem Path.finish {e : E} {s tr cut rest} (h : Path e cut s tr)
    (hne : ∃ t, cut t) (k : ∀ t, t.fault = false → cut t → Progress e t rest) :
    Progress e s (tr ++ rest) := by
  induction h with
  | reached hf hc => exact k _ hf hc
  | stop he _ _ _ _ _ => obtain ⟨t,ht⟩ := hne; rw [he] at ht; contradiction
  | jump hf v f _ ih => exact .jump hf v f ih
  | silent hf v pc f _ ih => exact .silent hf v pc f ih
  | access hf v pc f _ ih => exact .access hf v pc f ih

/-- Keep cut points distinct from exit even for an unreachable invariant.
    The fault disjunct is impossible at a reached cut by Path.reached. -/
def boundary (inv : S → Prop) (s : S) := inv s ∨ s.fault = true

theorem Path.resume {e : E} {s tr inv rest} (h : Path e (boundary inv) s tr)
    (k : ∀ t, t.fault = false → inv t → Progress e t rest) :
    Progress e s (tr ++ rest) := by
  apply h.finish ⟨{s with fault := true}, Or.inr rfl⟩
  intro t hf ht
  exact k t hf (ht.resolve_right (by simp [hf]))

/-- A loop head carries a logical index and the remaining access trace.
    Each iteration may branch, but must strictly decrease the variant. -/
structure LoopRefines {ι : Type} (e : E) (inv : ι → S → Prop)
    (variant : ι → Nat) (trace : ι → List Access) : Prop where
  step : ∀ i s, s.fault = false → inv i s →
    (∀ a ∈ trace i, Access.backed e a) →
    Progress e s (trace i) ∨
      ∃ j chunk, variant j < variant i ∧ trace i = chunk ++ trace j ∧
        Path e (boundary (inv j)) s chunk

theorem LoopRefines.run {ι : Type} {e : E} {inv : ι → S → Prop} {variant trace}
    (loop : LoopRefines e inv variant trace) (i : ι) (s : S)
    (hf : s.fault = false) (hi : inv i s) (ok : ∀ a ∈ trace i, Access.backed e a) :
    Progress e s (trace i) := by
  match loop.step i s hf hi ok with
  | .inl done => exact done
  | .inr ⟨j,chunk,lt,eq,path⟩ =>
    rw [eq] at ok ⊢
    exact path.resume fun t h ht =>
      loop.run j t h ht (fun a ha => ok a (List.mem_append_right _ ha))
termination_by variant i

#print axioms segmentCert
#print axioms Path.finish
#print axioms Path.resume
#print axioms LoopRefines.run

theorem Progress.run {e : E} {s tr} (h : Progress e s tr) :
    ∃ rs t, Run e s rs t ∧ t.pc = e.code.length ∧ t.fault = false ∧
      rs = rs.dropLast ++ [done] := by
  induction h with
  | reached _ h => exact h.elim
  | @stop s t _ _ hv ht hf _ => exact ⟨[done],t,⟨t,hv,rfl⟩,ht,hf,rfl⟩
  | jump _ hv _ _ ih | silent _ hv _ _ _ ih | access _ hv _ _ _ ih =>
    obtain ⟨rs,t,hr,ht,hf,hl⟩ := ih
    refine ⟨_ :: rs,t,⟨_,hv,hr⟩,ht,hf,?_⟩
    cases rs with
    | nil => simp at hl
    | cons r rs => exact congrArg (List.cons _) hl

/-- Specialization to the model's actual launched thread environment. -/
theorem Refines.launch {body tr} (h : Refines body tr) (l : KLaunch) (d : KDecoded)
    (c t : Nat) (hd : d.body = body)
    (ha : ∀ a ∈ tr, Access.backed (l.env d c t) a) :
    Progress (l.env d c t) (l.env d c t).start tr := h _ hd rfl ha

#print axioms Refines.launch
#print axioms prefixCert
#print axioms Progress.run
#print axioms refineCert
end ExpLUT
