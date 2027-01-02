import PE.ExpLUT.ReductionGoals
import SigabaNeoStd.Circuit.Ports.Query

/-!
# The replaced oracle nodes of the attribute-hiding reduction: stores and single steps

Shared tools of the proof of `Red.OracleGoal` (`PE.ExpLUT.ReductionOracle`).

* `Eg C F`: the reduction's own part of the store with the contents `F name` in each own buffer;
  `E C inst il st` is `Eg C (fE …)` (`E_eq`). Reading and writing an own buffer of
  `Eg C F ++ s.prefixed ap` reads and updates `F` (`readRef_Eg`, `writeRef_rg`).
* `run_call_own`: a call whose inputs and outputs are own buffers, in bounds, draws its coins and
  updates `F` (`updR`); `run_copy_own`, `run_select_own`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Arch

variable (C : Consts)

/-! ### Own buffers -/

/-- The names of the reduction's own buffers. -/
def ownNames : List String := (ownBuffers C).map (·.name)

/-- The names of the own code's buffers. -/
def rawNames : List String := ownRaw.buffers.map (·.name)

theorem ownNames_eq : ownNames C = rawNames.map (rp ++ ·) ++
    ["r.l", "r.one1", "r.t", "r.t2", "r.in", "r.inl", "r.il", "r.Z"] := by
  simp [ownNames, ownBuffers, ownBufs, rawNames, cbuf, List.map_map, Function.comp_def]

theorem fresh_rp (x : String) : Fresh ap (rp ++ x) := by
  rintro ⟨t, ht⟩
  simp [ap, rp, String.toList_append] at ht

theorem fresh_ownNames {b : String} (hb : b ∈ ownNames C) : Fresh ap b := by
  rw [ownNames_eq] at hb
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with ⟨x, -, rfl⟩ | h
  · exact fresh_rp x
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem fresh_own : ∀ b ∈ ownBuffers C, Fresh ap b.name := fun b hb =>
  fresh_ownNames C (List.mem_map_of_mem hb)

/-- The own part of the store with contents `F`. -/
def Eg (F : String → List ℕ) : Store :=
  (ownBuffers C).map fun b => (b.name, (F b.name).toArray)

theorem fresh_Eg (F : String → List ℕ) : ∀ e ∈ Eg C F, Fresh ap e.1 := by
  intro e he
  simp only [Eg, List.mem_map] at he
  obtain ⟨b, hb, rfl⟩ := he
  exact fresh_own C b hb

private theorem lookup_map_own (F : String → List ℕ) (P : Store) {b : String} :
    ∀ l : List Buffer, b ∈ l.map (·.name) →
      ((l.map fun x => (x.name, (F x.name).toArray)) ++ P).lookup b = some (F b).toArray
  | [], h => by simp at h
  | x :: l, h => by
    simp only [List.map_cons, List.cons_append, List.lookup_cons]
    by_cases hx : b = x.name
    · subst hx; simp
    · have : (b == x.name) = false := by simpa using hx
      rw [this]
      exact lookup_map_own F P l (by simpa [hx] using h)

theorem lookup_Eg (F : String → List ℕ) (P : Store) {b : String} (hb : b ∈ ownNames C) :
    (Eg C F ++ P).lookup b = some (F b).toArray :=
  lookup_map_own F P _ hb

private theorem put_prefixed_fresh {b : String} (hb : Fresh ap b) (s : Store) (a : Array ℕ) :
    (s.prefixed ap).put b a = s.prefixed ap := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    have hx : ¬ ap ++ e.1 = b := hb.append_ne e.1
    simp only [Store.prefixed, Store.put, List.map_cons, hx, ite_false, List.cons.injEq] at ih ⊢
    exact ⟨trivial, ih⟩

theorem put_Eg (F : String → List ℕ) (s : Store) {b : String} (hb : Fresh ap b) (a : Array ℕ) :
    (Eg C F ++ s.prefixed ap).put b a = Eg C (Function.update F b a.toList) ++ s.prefixed ap := by
  have e : (Eg C F ++ s.prefixed ap).put b a = (Eg C F).put b a ++ (s.prefixed ap).put b a := by
    simp [Store.put]
  rw [e, put_prefixed_fresh hb]
  congr 1
  simp only [Eg, Store.put, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, Function.update_apply]
  split
  · rename_i h; simp [h]
  · rfl

theorem Eg_congr {F G : String → List ℕ} (h : ∀ b ∈ ownNames C, F b = G b) : Eg C F = Eg C G := by
  simp only [Eg]
  apply List.map_congr_left
  intro b hb
  rw [h b.name (List.mem_map_of_mem hb)]

/-- The length of the own buffer `b`. -/
def ownL (b : String) : ℕ :=
  (((ownBuffers C).find? (·.name == b)).map fun x => x.length.eval 0 fun _ => 0).getD 0

/-- The width of the own buffer `b`. -/
def ownW (b : String) : ℕ :=
  (((ownBuffers C).find? (·.name == b)).map fun x => x.width.eval 0 fun _ => 0).getD 0

theorem own_const : ∀ x ∈ ownBuffers C, (∃ l, x.length = .const l) ∧ ∃ w, x.width = .const w := by
  intro b hb
  simp only [ownBuffers, ownBufs, List.mem_append, List.mem_map, cbuf, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with ⟨x, -, rfl⟩ | h
  · exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem buffer?_rcircuit_own (A : Implementation) (kA : ℕ) (a : Algorithm) {b : String}
    (hb : b ∈ ownNames C) : ∃ bf, (rcircuit C A kA a).buffer? b = some bf ∧
      (∀ κ env, bf.width.eval κ env = ownW C b) ∧ ∀ κ env, bf.length.eval κ env = ownL C b := by
  have hs : ((ownBuffers C).find? (·.name == b)).isSome := by
    rw [List.find?_isSome]
    simp only [ownNames, List.mem_map] at hb
    obtain ⟨x, hx, rfl⟩ := hb
    exact ⟨x, hx, by simp⟩
  obtain ⟨bf, hbf⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨⟨l, hl⟩, ⟨w, hw⟩⟩ := own_const C bf (List.mem_of_find?_eq_some hbf)
  refine ⟨bf, ?_, fun κ env => ?_, fun κ env => ?_⟩
  · simp only [Implementation.buffer?, rcircuit, List.find?_append, hbf, Option.some_or]
  · simp [ownW, hbf, hw, Size.eval]
  · simp [ownL, hbf, hl, Size.eval]

/-! ### Reading and writing own buffers -/

section RW

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]

theorem get_Eg (F : String → List ℕ) (P : Store) {b : String} (hb : b ∈ ownNames C) :
    (Store.get (Eg C F ++ P) b : m (Array ℕ)) = pure (F b).toArray := by
  simp [Store.get, lookup_Eg C F P hb]

theorem readRef_Eg (κ : ℕ) (F : String → List ℕ) (P : Store) (env : String → ℕ) (r : Ref) (c : ℕ)
    (hb : r.buf ∈ ownNames C) (h : r.idx.eval κ env + c ≤ (F r.buf).length) :
    (readRef κ (Eg C F ++ P) env r c : m (List ℕ)) =
      pure (((F r.buf).drop (r.idx.eval κ env)).take c) := by
  unfold readRef
  rw [get_Eg C F P hb]
  simp only [pure_bind, guardM, List.size_toArray, h, decide_true, ite_true, LawfulFailure.pure_eq]
  rw [read_array _ _ _ (by simpa using h)]

/-- The contents after writing `ys` at the reference `r`. -/
def updR (κ : ℕ) (env : String → ℕ) (F : String → List ℕ) (r : Ref) (ys : List ℕ) :
    String → List ℕ :=
  Function.update F r.buf ((F r.buf).take (r.idx.eval κ env) ++ ys ++
    (F r.buf).drop (r.idx.eval κ env + ys.length))

theorem writeRef_rg (A : Implementation) (kA : ℕ) (a : Algorithm) (κ : ℕ) (F : String → List ℕ)
    (s : Store) (env : String → ℕ) (r : Ref) (ys : List ℕ) (hb : r.buf ∈ ownNames C)
    (hbd : r.idx.eval κ env + ys.length ≤ (F r.buf).length)
    (hw : ∀ y ∈ ys, y < 2 ^ ownW C r.buf) :
    (writeRef (rcircuit C A kA a) κ (Eg C F ++ s.prefixed ap) env r ys : m Store) =
      pure (Eg C (updR κ env F r ys) ++ s.prefixed ap) := by
  obtain ⟨bf, h1, h2, -⟩ := buffer?_rcircuit_own C A kA a hb
  unfold writeRef
  rw [get_Eg C F _ hb]
  have hw' : (ys.all fun x => decide (x < 2 ^ bf.width.eval κ env)) = true := by
    simpa [h2] using hw
  simp only [pure_bind, h1, guardM, List.size_toArray, hbd, decide_true, ite_true, hw',
    LawfulFailure.pure_eq]
  rw [write_array _ _ _ (by simpa using hbd), put_Eg C F s (fresh_ownNames C hb)]
  rfl

end RW

/-! ### Unique names -/

theorem ownNames_nodup : (ownNames C).Nodup := by
  rw [ownNames_eq]
  decide +kernel

theorem find_own : ∀ x ∈ ownBuffers C, (ownBuffers C).find? (·.name == x.name) = some x := by
  have hnd := ownNames_nodup C
  unfold ownNames at hnd
  generalize ownBuffers C = l at hnd ⊢
  induction l with
  | nil => simp
  | cons y l ih =>
    intro x hx
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have hne : (y.name == x.name) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; exact hnd.1 ⟨x, hx, h.symm⟩
      simp [List.find?, hne, ih hnd.2 x hx]

/-! ### The encoding -/

/-- The contents of the own buffers in `E`. -/
def fE (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ) (b : String) : List ℕ :=
  match ownVal C inst il st b with
  | some v => v
  | none => List.replicate (ownL C b) 0

theorem E_eq (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ) :
    E C inst il st = Eg C (fE C inst il st) := by
  simp only [E, Eg]
  apply List.map_congr_left
  intro b hb
  simp only [fE]
  cases ownVal C inst il st b.name with
  | some v => rfl
  | none =>
    simp only [ownL, find_own C b hb, Option.map_some, Option.getD_some]
    rfl

theorem encS_eq (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ) (s : Store) :
    encS C inst il st s = Eg C (fE C inst il st) ++ s.prefixed ap := by
  rw [encS, E_eq]

/-- The query word in `r.q` and `r.ql`. -/
def qk (F : String → List ℕ) (w : List Bool) : String → List ℕ :=
  Function.update (Function.update F "r.q" (fit C.L (bitsToNats w))) "r.ql" [w.length % 2 ^ C.W]

/-- The answer word in `r.ans` and `r.al`. -/
def ansU (F : String → List ℕ) (a : List Bool) : String → List ℕ :=
  Function.update (Function.update F "r.ans" (fit C.Lans (bitsToNats a))) "r.al"
    [a.length % 2 ^ C.W]

theorem mem_q : "r.q" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel
theorem mem_ql : "r.ql" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel
theorem mem_ans : "r.ans" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel
theorem mem_al : "r.al" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel
theorem mem_l : "r.l" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel
theorem mem_Z : "r.Z" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel

theorem withQuery_Eg (F : String → List ℕ) (s : Store) (w : List Bool) :
    withQuery C w (Eg C F ++ s.prefixed ap) = Eg C (qk C F w) ++ s.prefixed ap := by
  simp only [withQuery, put_Eg C F s (fresh_ownNames C (mem_q C)),
    put_Eg C _ s (fresh_ownNames C (mem_ql C)), qk, List.toList_toArray]

theorem withAns_Eg (F : String → List ℕ) (s : Store) (a : List Bool) :
    withAns C a (Eg C F ++ s.prefixed ap) = Eg C (ansU C F a) ++ s.prefixed ap := by
  simp only [withAns, put_Eg C F s (fresh_ownNames C (mem_ans C)),
    put_Eg C _ s (fresh_ownNames C (mem_al C)), ansU, List.toList_toArray]

/-! ### Single steps on own buffers -/

theorem length_updR (κ : ℕ) (env : String → ℕ) (F : String → List ℕ) (r : Ref) (ys : List ℕ)
    (h : r.idx.eval κ env + ys.length ≤ (F r.buf).length) (b : String) :
    (updR κ env F r ys b).length = (F b).length := by
  simp only [updR, Function.update_apply]
  split
  · rename_i hb; subst hb; simp; omega
  · rfl

/-- The writes of a list of outputs. -/
def updAll (κ : ℕ) (env : String → ℕ) (F : String → List ℕ) (ws : List (Ref × List ℕ)) :
    String → List ℕ :=
  ws.foldl (fun G w => updR κ env G w.1 w.2) F

theorem foldlM_writes (A : Implementation) (kA : ℕ) (a : Algorithm) (κ : ℕ) (env : String → ℕ)
    (s : Store) : ∀ (ws : List (Ref × List ℕ)) (F : String → List ℕ),
    (∀ w ∈ ws, w.1.buf ∈ ownNames C ∧ w.1.idx.eval κ env + w.2.length ≤ (F w.1.buf).length ∧
      ∀ y ∈ w.2, y < 2 ^ ownW C w.1.buf) →
    (ws.foldlM (fun s (w : Ref × List ℕ) => writeRef (rcircuit C A kA a) κ s env w.1 w.2)
        (Eg C F ++ s.prefixed ap) : NB Store) =
      pure (Eg C (updAll κ env F ws) ++ s.prefixed ap)
  | [], F, _ => rfl
  | w :: ws, F, h => by
    obtain ⟨h1, h2, h3⟩ := h w List.mem_cons_self
    rw [List.foldlM_cons, writeRef_rg C A kA a κ F s env w.1 w.2 h1 h2 h3, pure_bind]
    refine foldlM_writes A kA a κ env s ws _ fun w' hw' => ?_
    obtain ⟨g1, g2, g3⟩ := h w' (List.mem_cons_of_mem _ hw')
    exact ⟨g1, by rw [length_updR κ env F w.1 w.2 h2]; exact g2, g3⟩

theorem mapM_eq_pure_of {α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : α → m β) (g : α → β) : ∀ (l : List α), (∀ q ∈ l, f q = pure (g q)) →
      l.mapM f = pure (l.map g)
  | [], _ => rfl
  | q :: l, h => by
    rw [List.mapM_cons, h q List.mem_cons_self, pure_bind,
      mapM_eq_pure_of f g l fun q' hq' => h q' (List.mem_cons_of_mem _ hq')]
    simp

/-- The inputs a call reads from own buffers with contents `F`. -/
def rdIns (kA : ℕ) (env : String → ℕ) (F : String → List ℕ) (op : Op) (ps : List Size)
    (ins : List Ref) : List (List ℕ) :=
  (op.component.inputs.zip ins).map fun q => ((F q.2.buf).drop (q.2.idx.eval kA env)).take
    (q.1.count.eval 0 (op.component.env (ps.map (·.eval kA env))))

/-- **A call on own buffers**: the inputs are read in bounds and fit their ports, the requirement
holds, and every output is written in bounds and fits its buffer. -/
theorem run_call_own (A : Implementation) (kA : ℕ) (a : Algorithm) (op : Op) (ps : List Size)
    (ins outs : List Ref) (env : String → ℕ) (F : String → List ℕ) (s : Store)
    (hl1 : ins.length = op.component.inputs.length) (hl2 : outs.length = op.component.outputs.length)
    (hin : ∀ q ∈ op.component.inputs.zip ins, q.2.buf ∈ ownNames C ∧
      q.2.idx.eval kA env + q.1.count.eval 0 (op.component.env (ps.map (·.eval kA env))) ≤
        (F q.2.buf).length)
    (hfit : ∀ q ∈ op.component.inputs.zip (rdIns kA env F op ps ins), ∀ x ∈ q.2,
      x < 2 ^ q.1.width.eval 0 (op.component.env (ps.map (·.eval kA env))))
    (hreq : op.component.require (ps.map (·.eval kA env)) (rdIns kA env F op ps ins) = true)
    (hout : ∀ cs, (op.component.meaning (ps.map (·.eval kA env)) (rdIns kA env F op ps ins) cs).length =
        outs.length ∧
      ∀ w ∈ outs.zip (op.component.meaning (ps.map (·.eval kA env)) (rdIns kA env F op ps ins) cs),
        w.1.buf ∈ ownNames C ∧ w.1.idx.eval kA env + w.2.length ≤ (F w.1.buf).length ∧
          ∀ y ∈ w.2, y < 2 ^ ownW C w.1.buf) :
    Node.run (rcircuit C A kA a) kA HB (.call op ps ins outs) env (Eg C F ++ s.prefixed ap) =
      HB.coins (op.component.randAt (ps.map (·.eval kA env))) >>= fun cs =>
        pure (Eg C (updAll kA env F (outs.zip (op.component.meaning (ps.map (·.eval kA env))
          (rdIns kA env F op ps ins) cs))) ++ s.prefixed ap) := by
  have hreads : ((op.component.inputs.zip ins).mapM fun (q : Port × Ref) =>
      (readRef kA (Eg C F ++ s.prefixed ap) env q.2
        (q.1.count.eval 0 (op.component.env (ps.map (·.eval kA env)))) : NB (List ℕ))) =
      pure (rdIns kA env F op ps ins) := by
    refine mapM_eq_pure_of _ _ _ fun q hq => ?_
    exact readRef_Eg C kA F _ env q.2 _ (hin q hq).1 (hin q hq).2
  have hfit' : ((op.component.inputs.zip (rdIns kA env F op ps ins)).all fun q =>
      q.2.all fun x => decide (x < 2 ^ q.1.width.eval 0 (op.component.env (ps.map (·.eval kA env)))))
        = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact hfit
  simp only [Node.run]
  rw [show (guardM (decide (ins.length = op.component.inputs.length ∧
      outs.length = op.component.outputs.length)) : NB Unit) = pure () by simp [guardM, hl1, hl2],
    pure_bind, hreads, pure_bind]
  simp only [guardM, hfit', hreq, if_true, pure_bind]
  congr 1; funext cs
  obtain ⟨ho1, ho2⟩ := hout cs
  simp only [ho1, decide_true, if_true, pure_bind]
  exact foldlM_writes C A kA a kA env s _ F ho2

theorem run_copy_own (A : Implementation) (kA : ℕ) (a : Algorithm) (d src : Ref) (c : Size)
    (env : String → ℕ) (F : String → List ℕ) (s : Store)
    (hs : src.buf ∈ ownNames C) (hsb : src.idx.eval kA env + c.eval kA env ≤ (F src.buf).length)
    (hd : d.buf ∈ ownNames C) (hdb : d.idx.eval kA env + c.eval kA env ≤ (F d.buf).length)
    (hw : ∀ y ∈ ((F src.buf).drop (src.idx.eval kA env)).take (c.eval kA env), y < 2 ^ ownW C d.buf) :
    Node.run (rcircuit C A kA a) kA HB (.copy d src c) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C (updR kA env F d (((F src.buf).drop (src.idx.eval kA env)).take
        (c.eval kA env))) ++ s.prefixed ap) := by
  simp only [Node.run]
  rw [readRef_Eg C kA F _ env src _ hs hsb, pure_bind]
  exact writeRef_rg C A kA a kA F s env d _ hd (by simp; omega) hw

end AdvancedCryptography.ExpLUT.Red.Oracle

end
