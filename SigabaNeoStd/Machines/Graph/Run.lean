import SigabaNeoStd.Machines.Graph.Basic
import Std.Data.String.ToNat

/-!
# Run lemmas for graphs

Rewriting lemmas for `Node.run` (one per node kind) and `Implementation.run`
(`Implementation.run_of_algorithm?`, with the initial store `Implementation.initStore`), and the
fact that a run never changes the keys of a store (`Node.run_withVals`). `Program.runOracle` is
unfolded through `Program.runOracleWith` (`SigabaNeoStd.Machines.Graph.Compose`).

**Two `pure`s.** Under `[Monad m] [Alternative m]` the `pure` of the run semantics (and of every
statement written in that context) is the one of `Alternative`, while `bind` and the laws of
`LawfulMonad` use the one of `Monad`. `LawfulFailure.pure_eq` says they agree.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SigabaNeo.Graph

section Run

variable {m : Type → Type} [Monad m] [Alternative m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m)

@[simp] theorem Node.run_seq (ns : List Node) (env : String → ℕ) (s : Store) :
    Node.run impl κ H (.seq ns) env s = Node.runAll impl κ H ns env s := by
  rw [Node.run]

@[simp] theorem Node.runAll_nil (env : String → ℕ) (s : Store) :
    Node.runAll impl κ H [] env s = pure s := by
  rw [Node.runAll]

@[simp] theorem Node.runAll_cons (n : Node) (ns : List Node) (env : String → ℕ) (s : Store) :
    Node.runAll impl κ H (n :: ns) env s =
      Node.run impl κ H n env s >>= fun s' => Node.runAll impl κ H ns env s' := by
  rw [Node.runAll]

theorem Node.runAll_append [LawfulMonad m] [LawfulFailure m] (ns ns' : List Node)
    (env : String → ℕ) (s : Store) :
    Node.runAll impl κ H (ns ++ ns') env s =
      Node.runAll impl κ H ns env s >>= fun s' => Node.runAll impl κ H ns' env s' := by
  induction ns generalizing s with
  | nil => simp [LawfulFailure.pure_eq]
  | cons n ns ih => simp [ih, bind_assoc]

theorem Node.run_loop (i : String) (n : Size) (b : Node) (env : String → ℕ) (s : Store) :
    Node.run impl κ H (.loop i n b) env s =
      (List.range (n.eval κ env)).foldlM (fun s k => b.run impl κ H (bindVar env i k) s) s := by
  rw [Node.run]

theorem Node.run_parallel (i : String) (n : Size) (b : Node) (env : String → ℕ) (s : Store) :
    Node.run impl κ H (.parallel i n b) env s =
      (List.range (n.eval κ env)).foldlM (fun s k => b.run impl κ H (bindVar env i k) s) s := by
  rw [Node.run]

@[simp] theorem Node.run_invoke (g : String) (sz : List Size) (bufs : List String)
    (env : String → ℕ) (s : Store) :
    Node.run impl κ H (.invoke g sz bufs) env s = failure := by
  rw [Node.run]

theorem Node.run_copy (d src : Ref) (c : Size) (env : String → ℕ) (s : Store) :
    Node.run impl κ H (.copy d src c) env s =
      readRef κ s env src (c.eval κ env) >>= fun xs => writeRef impl κ s env d xs := by
  rw [Node.run]

theorem Node.run_oracle (o : String) (ins outs : List (Ref × Size)) (env : String → ℕ)
    (s : Store) :
    Node.run impl κ H (.oracle o ins outs) env s = (do
      let xs ← ins.mapM fun (r, c) => do
        return (← readRef κ s env r (c.eval κ env), widthAt impl κ env r)
      guardM (xs.all fun (x, w) => x.all (· < 2 ^ w))
      let ys ← H.oracle o xs (outs.map fun (r, c) => (c.eval κ env, widthAt impl κ env r))
      guardM (ys.length = outs.length)
      (outs.zip ys).foldlM (fun s ((r, c), y) => do
        guardM (y.length = c.eval κ env)
        writeRef impl κ s env r y) s) := by
  rw [Node.run]

/-- The store an algorithm starts from: every buffer zero, then the inputs. -/
def Implementation.initStore (ins : List String) (xs : List (Array ℕ)) : Store :=
  (ins.zip xs).foldl (fun s (b, x) => s.put b x)
    (impl.buffers.map fun b => (b.name, Array.replicate (b.length.eval κ (impl.sizeEnv κ)) 0))

/-- The inputs have the lengths of their buffers and fit their widths (`Implementation.run`). -/
def Implementation.inputsFit (ins : List String) (xs : List (Array ℕ)) : Bool :=
  (ins.zip xs).all fun (b, x) => match impl.buffer? b with
    | some buf => x.size == buf.length.eval κ (impl.sizeEnv κ) &&
        x.toList.all (· < 2 ^ buf.width.eval κ (impl.sizeEnv κ))
    | none => false

theorem Implementation.run_of_algorithm? {alg : String} {a : Algorithm}
    (h : impl.algorithm? alg = some a) (xs : List (Array ℕ)) :
    impl.run κ H alg xs = (do
      guardM (xs.length = a.inputs.length)
      guardM (impl.inputsFit κ a.inputs xs)
      let s ← (impl.body a).run impl κ H (impl.sizeEnv κ) (impl.initStore κ a.inputs xs)
      a.outputs.mapM (Store.get s)) := by
  simp only [Implementation.run, h]
  rfl

theorem Implementation.run_of_algorithm?_none {alg : String} (h : impl.algorithm? alg = none)
    (xs : List (Array ℕ)) : impl.run κ H alg xs = failure := by
  simp only [Implementation.run, h]

end Run

/-! ### Keys of stores -/

theorem Store.keys_withVals (s t : Store) :
    (Store.withVals s t).map Prod.fst = s.map Prod.fst := by
  induction s generalizing t with
  | nil => rfl
  | cons e s ih =>
    cases t with
    | nil => obtain ⟨x, v⟩ := e; simp [Store.withVals, ih]
    | cons f t => simp [Store.withVals, ih]

theorem Store.withVals_of_keys {s t : Store} (h : t.map Prod.fst = s.map Prod.fst) :
    Store.withVals s t = t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [Store.withVals]
  | cons e s ih =>
    cases t with
    | nil => simp at h
    | cons f t =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [Store.withVals, ih h.2]
      rw [← h.1]

theorem Store.keys_put (s : Store) (b : String) (a : Array ℕ) :
    (s.put b a).map Prod.fst = s.map Prod.fst := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    simp only [Store.put, List.map_cons, List.map_map] at ih ⊢
    refine congrArg₂ _ ?_ ih
    split <;> rfl

/-- `Store.withVals` depends only on the keys of its first argument. -/
theorem Store.withVals_congr {s s' : Store} (h : s.map Prod.fst = s'.map Prod.fst) (t : Store) :
    Store.withVals s t = Store.withVals s' t := by
  induction s generalizing s' t with
  | nil => cases s' <;> simp_all [Store.withVals]
  | cons e s ih =>
    cases s' with
    | nil => simp at h
    | cons e' s' =>
      obtain ⟨a, va⟩ := e; obtain ⟨a', va'⟩ := e'
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases t with
      | nil => simp only [Store.withVals, ih h]
      | cons x t => obtain ⟨_, v⟩ := x; simp only [Store.withVals, ih h]

theorem Store.withVals_append (s s' t : Store) :
    Store.withVals (s ++ s') t = Store.withVals s t ++ Store.withVals s' (t.drop s.length) := by
  induction s generalizing t with
  | nil => rfl
  | cons e s ih =>
    cases t with
    | nil => obtain ⟨x, v⟩ := e; simpa [Store.withVals] using ih []
    | cons f t => simp [Store.withVals, ih]

theorem Store.lookup_put (s : Store) (b x : String) (a : Array ℕ) :
    (s.put b a).lookup x = if x = b then (s.lookup b).map fun _ => a else s.lookup x := by
  induction s with
  | nil => simp [Store.put]
  | cons e s ih =>
    obtain ⟨y, v⟩ := e
    have ih' : (Store.put s b a).lookup x =
        if x = b then (s.lookup b).map fun _ => a else s.lookup x := ih
    show ((if y = b then (y, a) else (y, v)) :: Store.put s b a).lookup x = _
    by_cases hy : y = b
    · subst hy
      by_cases hx : x = y
      · subst hx; simp [List.lookup]
      · have : (x == y) = false := by simpa using hx
        simp [List.lookup, this, ih', hx]
    · simp only [hy, ite_false, List.lookup]
      by_cases hx : x = y
      · subst hx
        have hxb : ¬ x = b := hy
        simp [hxb]
      · have : (x == y) = false := by simpa using hx
        simp only [this, ih']
        by_cases hxb : x = b
        · subst hxb; simp [this]
        · simp [hxb]

/-! ### A run keeps the keys -/

section Keys

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]

/-- The computation returns a store with the keys of `s`. -/
def KeepsAt (s : Store) (c : m Store) : Prop :=
  c = c >>= fun s' => pure (Store.withVals s s')

/-- `KeepsAt` for a computation returning a store and a flag. -/
def KeepsAtP (s : Store) (c : m (Store × Bool)) : Prop :=
  c = c >>= fun p => pure (Store.withVals s p.1, p.2)

theorem keepsAt_pure {s t : Store} (h : t.map Prod.fst = s.map Prod.fst) :
    KeepsAt s (pure t : m Store) := by
  simp [KeepsAt, LawfulFailure.pure_eq, Store.withVals_of_keys h]

theorem keepsAt_pure' {s t : Store} (h : t.map Prod.fst = s.map Prod.fst) :
    KeepsAt s (@Pure.pure m (@Applicative.toPure m Monad.toApplicative) Store t) := by
  simp [KeepsAt, LawfulFailure.pure_eq, Store.withVals_of_keys h]

theorem keepsAt_failure {s : Store} : KeepsAt s (failure : m Store) := by
  unfold KeepsAt; rw [LawfulFailure.failure_bind]

theorem keepsAt_bind_const {α : Type} {s : Store} {c : m α} {k : α → m Store}
    (h : ∀ x, KeepsAt s (k x)) : KeepsAt s (c >>= k) := by
  unfold KeepsAt at *
  rw [bind_assoc]
  exact congrArg _ (funext h)

theorem keepsAt_bind {s : Store} {c : m Store} {k : Store → m Store} (hc : KeepsAt s c)
    (hk : ∀ s₁, KeepsAt s₁ (k s₁)) : KeepsAt s (c >>= k) := by
  have e : c >>= k = c >>= fun s₁ => k (Store.withVals s s₁) := by
    conv_lhs => rw [hc]
    simp [bind_assoc, LawfulFailure.pure_eq]
  unfold KeepsAt
  rw [e, bind_assoc]
  congr 1
  funext s₁
  have hk' := hk (Store.withVals s s₁)
  unfold KeepsAt at hk'
  calc k (Store.withVals s s₁)
      = k (Store.withVals s s₁) >>= fun s' => pure (Store.withVals (Store.withVals s s₁) s') := hk'
    _ = (k (Store.withVals s s₁) >>= fun s' => pure (Store.withVals (Store.withVals s s₁) s'))
          >>= fun s' => pure (Store.withVals s s') := by
        rw [bind_assoc]; congr 1; funext s'
        simp only [LawfulFailure.pure_eq, pure_bind]
        rw [Store.withVals_of_keys (s := s)
          (t := Store.withVals (Store.withVals s s₁) s')
          (by rw [Store.keys_withVals, Store.keys_withVals])]
    _ = _ := by rw [← hk']

theorem keepsAt_foldlM {α : Type} (f : Store → α → m Store) (hf : ∀ s a, KeepsAt s (f s a))
    (l : List α) (s : Store) : KeepsAt s (l.foldlM f s) := by
  induction l generalizing s with
  | nil => exact keepsAt_pure' rfl
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact keepsAt_bind (hf s a) ih

theorem keepsAtP_pure {s t : Store} (h : t.map Prod.fst = s.map Prod.fst) (b : Bool) :
    KeepsAtP s (pure (t, b) : m (Store × Bool)) := by
  simp [KeepsAtP, LawfulFailure.pure_eq, Store.withVals_of_keys h]

theorem keepsAtP_pure' {s t : Store} (h : t.map Prod.fst = s.map Prod.fst) (b : Bool) :
    KeepsAtP s (@Pure.pure m (@Applicative.toPure m Monad.toApplicative) _ (t, b)) := by
  simp [KeepsAtP, Store.withVals_of_keys h]

theorem keepsAtP_bind_const {α : Type} {s : Store} {c : m α} {k : α → m (Store × Bool)}
    (h : ∀ x, KeepsAtP s (k x)) : KeepsAtP s (c >>= k) := by
  unfold KeepsAtP at *
  rw [bind_assoc]
  exact congrArg _ (funext h)

theorem keepsAtP_bind {s : Store} {c : m Store} {k : Store → m (Store × Bool)}
    (hc : KeepsAt s c) (hk : ∀ s₁, KeepsAtP s₁ (k s₁)) : KeepsAtP s (c >>= k) := by
  have e : c >>= k = c >>= fun s₁ => k (Store.withVals s s₁) := by
    conv_lhs => rw [hc]
    simp [bind_assoc, LawfulFailure.pure_eq]
  unfold KeepsAtP
  rw [e, bind_assoc]
  congr 1
  funext s₁
  have hk' := hk (Store.withVals s s₁)
  unfold KeepsAtP at hk'
  calc k (Store.withVals s s₁)
      = k (Store.withVals s s₁) >>= fun p =>
          pure (Store.withVals (Store.withVals s s₁) p.1, p.2) := hk'
    _ = (k (Store.withVals s s₁) >>= fun p =>
          pure (Store.withVals (Store.withVals s s₁) p.1, p.2))
          >>= fun p => pure (Store.withVals s p.1, p.2) := by
        rw [bind_assoc]; congr 1; funext p
        simp only [LawfulFailure.pure_eq, pure_bind]
        rw [Store.withVals_of_keys (s := s)
          (t := Store.withVals (Store.withVals s s₁) p.1)
          (by rw [Store.keys_withVals, Store.keys_withVals])]
    _ = _ := by rw [← hk']

theorem keepsAtP_bindP {s : Store} {c : m (Store × Bool)} {k : Store × Bool → m (Store × Bool)}
    (hc : KeepsAtP s c) (hk : ∀ p, KeepsAtP p.1 (k p)) : KeepsAtP s (c >>= k) := by
  have e : c >>= k = c >>= fun p => k (Store.withVals s p.1, p.2) := by
    conv_lhs => rw [hc]
    simp [bind_assoc, LawfulFailure.pure_eq]
  unfold KeepsAtP
  rw [e, bind_assoc]
  congr 1
  funext p
  have hk' := hk (Store.withVals s p.1, p.2)
  unfold KeepsAtP at hk'
  calc k (Store.withVals s p.1, p.2)
      = k (Store.withVals s p.1, p.2) >>= fun q =>
          pure (Store.withVals (Store.withVals s p.1) q.1, q.2) := hk'
    _ = (k (Store.withVals s p.1, p.2) >>= fun q =>
          pure (Store.withVals (Store.withVals s p.1) q.1, q.2))
          >>= fun q => pure (Store.withVals s q.1, q.2) := by
        rw [bind_assoc]; congr 1; funext q
        simp only [LawfulFailure.pure_eq, pure_bind]
        rw [Store.withVals_of_keys (s := s)
          (t := Store.withVals (Store.withVals s p.1) q.1)
          (by rw [Store.keys_withVals, Store.keys_withVals])]
    _ = _ := by rw [← hk']

theorem keepsAtP_foldlM {α : Type} (f : Store × Bool → α → m (Store × Bool))
    (hf : ∀ p a, KeepsAtP p.1 (f p a)) (l : List α) (p : Store × Bool) :
    KeepsAtP p.1 (l.foldlM f p) := by
  induction l generalizing p with
  | nil => exact keepsAtP_pure' rfl p.2
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact keepsAtP_bindP (hf p a) ih

theorem keepsAt_of_keepsAtP {s : Store} {c : m (Store × Bool)} (hc : KeepsAtP s c) :
    KeepsAt s (c >>= fun p => match p with | (s', _) => pure s') := by
  unfold KeepsAt
  conv_lhs => rw [hc]
  simp [bind_assoc, LawfulFailure.pure_eq]

variable (impl : Implementation) (κ : ℕ) (H : Handler m)

theorem keepsAt_writeRef (s : Store) (env : String → ℕ) (r : Ref) (xs : List ℕ) :
    KeepsAt s (writeRef (m := m) impl κ s env r xs) := by
  unfold writeRef
  refine keepsAt_bind_const fun a => ?_
  split
  · refine keepsAt_bind_const fun _ => keepsAt_bind_const fun _ => keepsAt_pure ?_
    exact Store.keys_put _ _ _
  · exact keepsAt_failure

mutual
theorem Node.keepsAt_run : ∀ (n : Node) (env : String → ℕ) (s : Store),
    KeepsAt s (Node.run impl κ H n env s)
  | .call op ps ins outs, env, s => by
    rw [Node.run]
    refine keepsAt_bind_const fun _ => keepsAt_bind_const fun _ => keepsAt_bind_const fun _ =>
      keepsAt_bind_const fun _ => keepsAt_bind_const fun _ => keepsAt_bind_const fun _ => ?_
    exact keepsAt_foldlM _ (fun s _ => keepsAt_writeRef impl κ s env _ _) _ _
  | .seq ns, env, s => by rw [Node.run]; exact Node.keepsAt_runAll ns env s
  | .parallel i n b, env, s => by
    rw [Node.run]
    exact keepsAt_foldlM _ (fun s k => Node.keepsAt_run b _ s) _ _
  | .loop i n b, env, s => by
    rw [Node.run]
    exact keepsAt_foldlM _ (fun s k => Node.keepsAt_run b _ s) _ _
  | .until i m stop b, env, s => by
    rw [Node.run]
    refine keepsAt_of_keepsAtP (keepsAtP_foldlM _ ?_ _ (s, false))
    rintro ⟨s', done⟩ k
    dsimp only
    split
    · exact keepsAtP_pure rfl true
    · refine keepsAtP_bind (Node.keepsAt_run b _ s') fun s₁ =>
        keepsAtP_bind_const fun _ => keepsAtP_pure rfl _
  | .copy d src c, env, s => by
    rw [Node.run]
    exact keepsAt_bind_const fun _ => keepsAt_writeRef impl κ s env _ _
  | .select d c a b, env, s => by
    rw [Node.run]
    exact keepsAt_bind_const fun _ => keepsAt_bind_const fun _ => keepsAt_writeRef impl κ s env _ _
  | .gather d buf x, env, s => by
    rw [Node.run]
    refine keepsAt_bind_const fun _ => keepsAt_bind_const fun _ => ?_
    split <;> first | exact keepsAt_failure | exact keepsAt_writeRef impl κ s env _ _
  | .oracle o ins outs, env, s => by
    rw [Node.run]
    refine keepsAt_bind_const fun _ => keepsAt_bind_const fun _ => keepsAt_bind_const fun _ =>
      keepsAt_bind_const fun _ => ?_
    exact keepsAt_foldlM _ (fun s _ => keepsAt_bind_const fun _ => keepsAt_writeRef impl κ s env _ _)
      _ _
  | .invoke .., env, s => by rw [Node.run]; exact keepsAt_failure

theorem Node.keepsAt_runAll : ∀ (ns : List Node) (env : String → ℕ) (s : Store),
    KeepsAt s (Node.runAll impl κ H ns env s)
  | [], env, s => by rw [Node.runAll]; exact keepsAt_pure rfl
  | n :: ns, env, s => by
    rw [Node.runAll]
    exact keepsAt_bind (Node.keepsAt_run n env s) fun s₁ => Node.keepsAt_runAll ns env s₁
end

/-- A run never changes the keys of a store. -/
theorem Node.run_withVals (n : Node) (env : String → ℕ) (s : Store) :
    Node.run impl κ H n env s =
      Node.run impl κ H n env s >>= fun s' => pure (Store.withVals s s') :=
  Node.keepsAt_run impl κ H n env s

end Keys

/-- The decimal numeral of `n` reads back as `n`. -/
theorem toNat?_toString (n : ℕ) : (toString n).toNat? = some n := by
  have hd : ∀ c ∈ (toString n).toList, c.isDigit = true := by
    intro c hc
    rw [show toString n = n.repr from rfl, Nat.toList_repr] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have hu : ∀ c ∈ (toString n).toList, c ≠ '_' := by
    intro c hc h; have := hd c hc; subst h; simp at this
  have hne : (toString n).toList ≠ [] := by
    rw [show toString n = n.repr from rfl, Nat.toList_repr]; exact Nat.toDigits_ne_nil
  have hnat : (toString n).isNat = true := by
    rw [String.isNat_iff]
    refine ⟨fun h => hne (by rw [h]; rfl), fun c hc => Or.inl (hd c hc), fun h => ?_,
      fun h => ?_, fun h => ?_⟩
    · exact hu '_' (h.subset (by simp)) rfl
    · exact hu '_' (List.mem_of_head? h) rfl
    · exact hu '_' (List.mem_of_getLast? h) rfl
  rw [String.toNat?_eq_some_ofDigitChars hnat, List.filter_eq_self.2]
  · rw [show toString n = n.repr from rfl, Nat.toList_repr, Nat.ofDigitChars_ten_toDigits]
  · intro c hc; simpa using hu c hc

end SigabaNeo.Graph

namespace SigabaNeo.Program

open Graph

/-- `raw` keeps the buffers. -/
@[simp] theorem raw_buffer? (impl : Implementation) (b : String) :
    (raw impl).buffer? b = impl.buffer? b := rfl

@[simp] theorem raw_sizes (impl : Implementation) : (raw impl).sizes = [] := rfl

/-- On `raw`, resolving changes nothing. -/
@[simp] theorem raw_resolve (impl : Implementation) (e : Size) : (raw impl).resolve e = e := rfl

/-- The shapes read the declared expressions in the environment of the named sizes. -/
theorem shapes_eq (impl : Implementation) (κ : ℕ) (bufs : List String) :
    shapes impl κ bufs = bufs.map fun b =>
      ((((impl.buffer? b).map (fun x : Buffer => x.length)).getD 0).eval κ (impl.sizeEnv κ),
        (((impl.buffer? b).map (fun x : Buffer => x.width)).getD 0).eval κ (impl.sizeEnv κ)) := rfl

end SigabaNeo.Program
