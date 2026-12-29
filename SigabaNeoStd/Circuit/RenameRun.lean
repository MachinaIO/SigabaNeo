import SigabaNeoStd.Circuit.Rename
import SigabaNeoStd.Circuit.Run

/-!
# Runs of renamed circuits

Running the renamed copy of a node of `A` inside a host `R` (`HostsBuffers R A p`), on a store whose
host part `sW` has names fresh for `p`, is running the node in `A` on the renamed part, with the
oracles moved back (`Node.run_prefixed`). Renaming commutes with the expansion of subcircuits
(`Node.expand_prefixed`), so a whole renamed circuit runs as the original (`Implementation.run_prefixed`).
-/

namespace SigabaNeo.Circuit

theorem Store.prefixed_put (p : String) (s : Store) (b : String) (a : Array ℕ) :
    (s.prefixed p).put (p ++ b) a = (s.put b a).prefixed p := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    simp only [Store.prefixed, Store.put, List.map_cons, List.cons.injEq] at ih ⊢
    refine ⟨?_, ih⟩
    by_cases h : e.1 = b
    · simp [h]
    · have : ¬ p ++ e.1 = p ++ b := fun h' => h (String.append_right_inj p |>.mp h')
      simp [h, this]

private theorem lookup_prefixed (p : String) (sA : Store) (b : String) :
    (sA.prefixed p).lookup (p ++ b) = sA.lookup b := by
  induction sA with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨x, v⟩ := e
    simp only [Store.prefixed, List.map_cons, List.lookup_cons] at ih ⊢
    by_cases h : b = x
    · subst h; simp
    · have : ¬ p ++ b = p ++ x := fun h' => h (String.append_right_inj p |>.mp h')
      have h1 : (p ++ b == p ++ x) = false := by simpa using this
      have h2 : (b == x) = false := by simpa using h
      simp only [h1, h2, ih]

theorem Store.lookup_append_prefixed {p : String} {sW : Store} (hW : ∀ e ∈ sW, Fresh p e.1)
    (sA : Store) (b : String) : (sW ++ sA.prefixed p).lookup (p ++ b) = sA.lookup b := by
  induction sW with
  | nil => exact lookup_prefixed p sA b
  | cons e s ih =>
    obtain ⟨x, v⟩ := e
    have hx : ¬ p ++ b = x := (hW _ List.mem_cons_self).append_ne b
    have h1 : (p ++ b == x) = false := by simpa using hx
    simp only [List.cons_append, List.lookup_cons, h1]
    exact ih fun e he => hW e (List.mem_cons_of_mem _ he)

private theorem put_fresh {p : String} {sW : Store} (hW : ∀ e ∈ sW, Fresh p e.1) (b : String)
    (a : Array ℕ) : sW.put (p ++ b) a = sW := by
  induction sW with
  | nil => rfl
  | cons e s ih =>
    have hx : ¬ e.1 = p ++ b := (hW _ List.mem_cons_self).ne_append b
    simp only [Store.put, List.map_cons, hx, ite_false, List.cons.injEq] at ih ⊢
    exact ⟨trivial, ih fun e he => hW e (List.mem_cons_of_mem _ he)⟩

private theorem put_append_prefixed {p : String} {sW : Store} (hW : ∀ e ∈ sW, Fresh p e.1)
    (sA : Store) (b : String) (a : Array ℕ) :
    (sW ++ sA.prefixed p).put (p ++ b) a = sW ++ (sA.put b a).prefixed p := by
  have : (sW ++ sA.prefixed p).put (p ++ b) a =
      sW.put (p ++ b) a ++ (sA.prefixed p).put (p ++ b) a := by
    simp [Store.put]
  rw [this, put_fresh hW, Store.prefixed_put]

private theorem inlineAll_eq_map (subs : List Subcircuit) (ns : List Node) :
    Node.inlineAll subs ns = ns.map (Node.inline subs) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [Node.inlineAll, ih]

private theorem foldl_inline_seq (subs : List Subcircuit) (l : List ℕ) (ns : List Node) :
    l.foldl (fun n _ => n.inline subs) (Node.seq ns) =
      .seq (ns.map fun n => l.foldl (fun n _ => n.inline subs) n) := by
  induction l generalizing ns with
  | nil => simp
  | cons k l ih =>
    simp only [List.foldl_cons]
    rw [show (Node.seq ns).inline subs = .seq (Node.inlineAll subs ns) by simp [Node.inline], ih,
      inlineAll_eq_map, List.map_map]
    rfl

theorem Node.expand_seq (subs : List Subcircuit) (ns : List Node) :
    (Node.seq ns).expand subs = .seq (ns.map (·.expand subs)) := by
  simp only [Node.expand]
  exact foldl_inline_seq subs _ ns

mutual
private theorem inline_of_hasInvoke (subs : List Subcircuit) :
    ∀ n : Node, n.hasInvoke = false → n.inline subs = n
  | .seq ns, h => by
    simp only [Node.hasInvoke] at h
    simp only [Node.inline, inlineAll_of_hasInvoke subs ns h]
  | .parallel i n b, h => by
    simp only [Node.hasInvoke] at h; simp only [Node.inline, inline_of_hasInvoke subs b h]
  | .loop i n b, h => by
    simp only [Node.hasInvoke] at h; simp only [Node.inline, inline_of_hasInvoke subs b h]
  | .until i m s b, h => by
    simp only [Node.hasInvoke] at h; simp only [Node.inline, inline_of_hasInvoke subs b h]
  | .invoke .., h => by simp [Node.hasInvoke] at h
  | .call .., _ | .copy .., _ | .select .., _ | .gather .., _ | .oracle .., _ => by
    simp [Node.inline]

private theorem inlineAll_of_hasInvoke (subs : List Subcircuit) :
    ∀ ns : List Node, Node.hasInvokeAll ns = false → Node.inlineAll subs ns = ns
  | [], _ => rfl
  | n :: ns, h => by
    simp only [Node.hasInvokeAll, Bool.or_eq_false_iff] at h
    simp only [Node.inlineAll, inline_of_hasInvoke subs n h.1, inlineAll_of_hasInvoke subs ns h.2]
end

theorem Node.expand_of_hasInvoke {n : Node} (h : n.hasInvoke = false) (subs : List Subcircuit) :
    n.expand subs = n := by
  simp only [Node.expand]
  induction (List.range (subs.length + 1)) with
  | nil => rfl
  | cons k l ih =>
    simp only [List.foldl_cons, inline_of_hasInvoke subs n h]
    exact ih

/-! ### Renaming commutes with substitution and expansion -/

private theorem ref_prefixed_map (p : String) (σ : String → Option Size) (ρ ρ' : String → String)
    (hρ : ∀ b, ρ' (p ++ b) = p ++ ρ b) (r : Ref) :
    ((r.prefixed p).subst σ).rename ρ' = ((r.subst σ).rename ρ).prefixed p := by
  cases r; simp [Ref.prefixed, Ref.subst, Ref.rename, hρ]

mutual
private theorem map_prefixed (p : String) (orc : String → String) (ρ ρ' : String → String)
    (hρ : ∀ b, ρ' (p ++ b) = p ++ ρ b) :
    ∀ (σ : String → Option Size) (n : Node),
      (n.prefixed p orc).map σ ρ' = (n.map σ ρ).prefixed p orc
  | σ, .call op ps ins outs => by
    simp [Node.prefixed, Node.map, ref_prefixed_map p σ ρ ρ' hρ]
  | σ, .seq ns => by
    simp only [Node.prefixed, Node.map, mapAll_prefixed p orc ρ ρ' hρ σ ns]
  | σ, .parallel i n b => by
    simp only [Node.prefixed, Node.map, map_prefixed p orc ρ ρ' hρ _ b]
  | σ, .loop i n b => by
    simp only [Node.prefixed, Node.map, map_prefixed p orc ρ ρ' hρ _ b]
  | σ, .until i m s b => by
    simp only [Node.prefixed, Node.map, map_prefixed p orc ρ ρ' hρ _ b,
      ref_prefixed_map p σ ρ ρ' hρ]
  | σ, .copy d s c => by simp only [Node.prefixed, Node.map, ref_prefixed_map p σ ρ ρ' hρ]
  | σ, .select d c a b => by simp only [Node.prefixed, Node.map, ref_prefixed_map p σ ρ ρ' hρ]
  | σ, .gather d buf x => by
    simp only [Node.prefixed, Node.map, ref_prefixed_map p σ ρ ρ' hρ, hρ]
  | σ, .oracle o ins outs => by
    simp [Node.prefixed, Node.map, ref_prefixed_map p σ ρ ρ' hρ]
  | σ, .invoke s sz bufs => by
    simp [Node.prefixed, Node.map, hρ]

private theorem mapAll_prefixed (p : String) (orc : String → String) (ρ ρ' : String → String)
    (hρ : ∀ b, ρ' (p ++ b) = p ++ ρ b) :
    ∀ (σ : String → Option Size) (ns : List Node),
      Node.mapAll σ ρ' (Node.prefixedAll p orc ns) = Node.prefixedAll p orc (Node.mapAll σ ρ ns)
  | _, [] => rfl
  | σ, n :: ns => by
    simp only [Node.prefixedAll, Node.mapAll, map_prefixed p orc ρ ρ' hρ σ n,
      mapAll_prefixed p orc ρ ρ' hρ σ ns]
end

private theorem lookup_map_prefixed (p : String) (l : List (String × String)) (x : String) :
    (l.map (Prod.map (fun x => p ++ x) fun x => p ++ x)).lookup (p ++ x) = (l.lookup x).map (p ++ ·) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, c⟩ := e
    by_cases h : x = a
    · subst h; simp
    · have h1 : (p ++ x == p ++ a) = false := by
        simpa using fun h' => h (String.append_right_inj p |>.mp h')
      have h2 : (x == a) = false := by simpa using h
      simp only [List.map_cons, Prod.map, List.lookup_cons, h1, h2, ih]

private theorem renameOf_prefixed (p : String) (bs cs : List String) (b : String) :
    renameOf ((bs.map (p ++ ·)).zip (cs.map (p ++ ·))) (p ++ b) = p ++ renameOf (bs.zip cs) b := by
  simp only [renameOf]
  rw [List.zip_map, lookup_map_prefixed]
  cases (bs.zip cs).lookup b <;> rfl

private theorem instantiate_prefixed (p : String) (orc : String → String) (g : Subcircuit)
    (sz : List Size) (bufs : List String) :
    (g.prefixed p orc).instantiate sz (bufs.map (p ++ ·)) = (g.instantiate sz bufs).prefixed p orc := by
  simp only [Subcircuit.instantiate, Subcircuit.prefixed]
  exact map_prefixed p orc _ _ (renameOf_prefixed p g.bufParams bufs) _ _

mutual
private theorem inline_prefixed (p : String) (orc : String → String) (subs : List Subcircuit) :
    ∀ n : Node, (n.prefixed p orc).inline (subs.map (Subcircuit.prefixed p orc)) =
      (n.inline subs).prefixed p orc
  | .seq ns => by
    simp only [Node.prefixed, Node.inline, inlineAll_prefixed p orc subs ns]
  | .parallel i n b => by simp only [Node.prefixed, Node.inline, inline_prefixed p orc subs b]
  | .loop i n b => by simp only [Node.prefixed, Node.inline, inline_prefixed p orc subs b]
  | .until i m s b => by simp only [Node.prefixed, Node.inline, inline_prefixed p orc subs b]
  | .invoke s sz bufs => by
    simp only [Node.prefixed, Node.inline, List.find?_map]
    have : ((fun g : Subcircuit => g.name == s) ∘ Subcircuit.prefixed p orc) =
        fun g : Subcircuit => g.name == s := rfl
    rw [this]
    cases subs.find? (·.name == s) with
    | none => rfl
    | some g => exact instantiate_prefixed p orc g sz bufs
  | .call .. | .copy .. | .select .. | .gather .. | .oracle .. => by
    simp [Node.prefixed, Node.inline]

private theorem inlineAll_prefixed (p : String) (orc : String → String) (subs : List Subcircuit) :
    ∀ ns : List Node, Node.inlineAll (subs.map (Subcircuit.prefixed p orc)) (Node.prefixedAll p orc ns) =
      Node.prefixedAll p orc (Node.inlineAll subs ns)
  | [] => rfl
  | n :: ns => by
    simp only [Node.prefixedAll, Node.inlineAll, inline_prefixed p orc subs n,
      inlineAll_prefixed p orc subs ns]
end

theorem Node.expand_prefixed (p : String) (orc : String → String) (subs : List Subcircuit)
    (n : Node) :
    (n.prefixed p orc).expand (subs.map (Subcircuit.prefixed p orc)) =
      (n.expand subs).prefixed p orc := by
  simp only [Node.expand, List.length_map]
  induction (List.range (subs.length + 1)) generalizing n with
  | nil => rfl
  | cons k l ih =>
    simp only [List.foldl_cons, inline_prefixed p orc subs n]
    exact ih _

theorem Implementation.hostsBuffers_prefixed (A : Implementation) (p : String)
    (orc : String → String) : HostsBuffers (A.prefixed p orc) A p := by
  intro b
  simp only [Implementation.buffer?, Implementation.prefixed, List.find?_map]
  congr 2
  funext x
  simp [Buffer.prefixed]

section Run

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

variable {m : Type → Type} [Monad m] [LawfulMonad m] [Alternative m] [LawfulFailure m]

private theorem foldlM_sim {α σA σR : Type} (g : σA → σR) (fR : σR → α → m σR)
    (fA : σA → α → m σA) (h : ∀ a s, fR (g s) a = fA s a >>= fun s' => pure (g s')) :
    ∀ (l : List α) (s : σA), l.foldlM fR (g s) = l.foldlM fA s >>= fun s' => pure (g s')
  | [], s => by simp
  | a :: l, s => by
    have ih := foldlM_sim g fR fA h l
    simp only [List.foldlM_cons, h, bind_assoc, LawfulFailure.pure_eq, pure_bind] at ih ⊢
    congr 1; funext s'
    exact ih s'

private theorem mapM_map' {α β γ : Type} (f : α → β) (g : β → m γ) :
    ∀ l : List α, (l.map f).mapM g = l.mapM (g ∘ f)
  | [] => by simp
  | a :: l => by simp [List.mapM_cons, mapM_map' f g l]

variable {R A : Implementation} {p : String} (hR : HostsBuffers R A p) (κ : ℕ)
  {sW : Store} (hW : ∀ e ∈ sW, Fresh p e.1)
include hW

private theorem get_prefixed (sA : Store) (b : String) :
    (Store.get (sW ++ sA.prefixed p) (p ++ b) : m (Array ℕ)) = Store.get sA b := by
  simp only [Store.get, Store.lookup_append_prefixed hW]

private theorem readRef_prefixed (sA : Store) (env : String → ℕ) (r : Ref) (c : ℕ) :
    (readRef κ (sW ++ sA.prefixed p) env (r.prefixed p) c : m (List ℕ)) = readRef κ sA env r c := by
  unfold readRef
  simp only [Ref.prefixed]
  rw [get_prefixed hW]
  rfl

omit hW in
include hR in
private theorem widthAt_prefixed (env : String → ℕ) (r : Ref) :
    widthAt R κ env (r.prefixed p) = widthAt A κ env r := by
  simp only [widthAt, Ref.prefixed, hR r.buf]
  cases A.buffer? r.buf <;> rfl

include hR in
private theorem writeRef_prefixed (sA : Store) (env : String → ℕ) (r : Ref) (xs : List ℕ) :
    (writeRef R κ (sW ++ sA.prefixed p) env (r.prefixed p) xs : m Store) =
      writeRef A κ sA env r xs >>= fun s => pure (sW ++ s.prefixed p) := by
  simp only [writeRef, Ref.prefixed, get_prefixed hW, hR r.buf, bind_assoc]
  congr 1; funext a
  cases A.buffer? r.buf with
  | none => simp [-bind_pure_comp]
  | some b =>
    simp only [Option.map_some, Buffer.prefixed, bind_assoc, LawfulFailure.pure_eq, pure_bind,
      put_append_prefixed hW]
    rfl

omit hW in
private theorem mapM_zip_map {α β γ : Type} (f g : α × β → m γ) (pre : β → β)
    (h : ∀ a b, f (a, pre b) = g (a, b)) :
    ∀ (as : List α) (bs : List β), (as.zip (bs.map pre)).mapM f = (as.zip bs).mapM g
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: as, b :: bs => by
    simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, h, mapM_zip_map f g pre h as bs]

omit hW in
private theorem mapM_map_congr {α β γ : Type} (f : β → m γ) (g : α → m γ) (pre : α → β)
    (h : ∀ a, f (pre a) = g a) : ∀ l : List α, (l.map pre).mapM f = l.mapM g
  | [] => by simp
  | a :: l => by simp only [List.map_cons, List.mapM_cons, h, mapM_map_congr f g pre h l]

/-- Writes along a zip whose references are renamed. -/
private theorem foldlM_zip_sim {β γ : Type} (pre : β → β) (fR fA : Store → β × γ → m Store)
    (h : ∀ b c s, fR (sW ++ s.prefixed p) (pre b, c) = fA s (b, c) >>= fun s' => pure (sW ++ s'.prefixed p)) :
    ∀ (bs : List β) (cs : List γ) (s : Store),
      ((bs.map pre).zip cs).foldlM fR (sW ++ s.prefixed p) =
        (bs.zip cs).foldlM fA s >>= fun s' => pure (sW ++ s'.prefixed p)
  | [], _, s => by simp
  | _ :: _, [], s => by simp
  | b :: bs, c :: cs, s => by
    have ih := foldlM_zip_sim pre fR fA h bs cs
    simp only [List.map_cons, List.zip_cons_cons, List.foldlM_cons, h, bind_assoc,
      LawfulFailure.pure_eq, pure_bind] at ih ⊢
    congr 1; funext s'
    exact ih s'

omit hW in
private theorem ite_prefixed (c : Prop) [Decidable c] (a b : Ref) :
    (if c then a.prefixed p else b.prefixed p) = (if c then a else b).prefixed p := by
  split <;> rfl

include hR

mutual
private theorem run_sim (orc : String → String) (H : Handler m) :
    ∀ (n : Node) (env : String → ℕ) (sA : Store),
      Node.run R κ H (n.prefixed p orc) env (sW ++ sA.prefixed p) =
        Node.run A κ (H.comap orc) n env sA >>= fun s => pure (sW ++ s.prefixed p)
  | .call op ps ins outs, env, sA => by
    simp only [Node.prefixed, Node.run, List.length_map, bind_assoc, Handler.comap_coins]
    congr 1; funext _
    congr 1
    · exact mapM_zip_map _ _ _ (fun q r => readRef_prefixed κ hW sA env r _) _ _
    funext xs
    congr 1; funext _; congr 1; funext _; congr 1; funext cs; congr 1; funext _
    refine foldlM_zip_sim (m := m) hW _ _ _ ?_ _ _ _
    intro r y s
    exact writeRef_prefixed hR κ hW s env r y
  | .seq ns, env, sA => by
    simp only [Node.prefixed, Node.run]
    exact runAll_sim orc H ns env sA
  | .parallel i n b, env, sA => by
    simp only [Node.prefixed, Node.run]
    refine foldlM_sim (m := m) (fun s => sW ++ s.prefixed p) _ _ ?_ _ sA
    intro k s
    exact run_sim orc H b _ s
  | .loop i n b, env, sA => by
    simp only [Node.prefixed, Node.run]
    refine foldlM_sim (m := m) (fun s => sW ++ s.prefixed p) _ _ ?_ _ sA
    intro k s
    exact run_sim orc H b _ s
  | .until i mm stop b, env, sA => by
    simp only [Node.prefixed, Node.run, bind_assoc]
    refine Eq.trans (congrArg (· >>= _) (foldlM_sim (m := m)
      (fun x : Store × Bool => (sW ++ x.1.prefixed p, x.2)) _
      (fun x k => if x.2 = true then pure (x.1, true) else do
        let s ← Node.run A κ (H.comap orc) b (bindVar env i k) x.1
        let c ← readRef κ s (bindVar env i k) stop 1
        pure (s, decide (c.headD 0 ≠ 0))) ?_ _ (sA, false))) ?_
    · rintro k ⟨s, done⟩
      cases done
      · simp only [Bool.false_eq_true, ite_false, run_sim orc H b _ s, bind_assoc,
          LawfulFailure.pure_eq, pure_bind, readRef_prefixed κ hW]
      · simp
    · simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind]
  | .copy d src c, env, sA => by
    simp only [Node.prefixed, Node.run, readRef_prefixed κ hW, writeRef_prefixed hR κ hW,
      bind_assoc]
  | .select d c a b, env, sA => by
    simp only [Node.prefixed, Node.run, readRef_prefixed κ hW, writeRef_prefixed hR κ hW,
      bind_assoc]
    refine bind_congr fun x => ?_
    rw [ite_prefixed, readRef_prefixed κ hW]
  | .gather d buf x, env, sA => by
    simp only [Node.prefixed, Node.run, readRef_prefixed κ hW, get_prefixed hW, bind_assoc]
    refine bind_congr fun k => bind_congr fun a => ?_
    split
    · exact writeRef_prefixed hR κ hW _ _ _ _
    · exact (LawfulFailure.failure_bind _).symm
  | .oracle o ins outs, env, sA => by
    simp only [Node.prefixed, Node.run, bind_assoc]
    have e1 : List.mapM (m := m) (fun x => do
          let v ← readRef κ (sW ++ Store.prefixed p sA) env x.1 (Size.eval κ env x.2)
          pure (v, widthAt R κ env x.1)) (List.map (fun rc => (Ref.prefixed p rc.1, rc.2)) ins) =
        List.mapM (m := m) (fun x => do
          let v ← readRef κ sA env x.1 (Size.eval κ env x.2)
          pure (v, widthAt A κ env x.1)) ins :=
      by
        refine mapM_map_congr _ _ _ ?_ ins
        intro rc
        simp only [readRef_prefixed κ hW, widthAt_prefixed hR κ]
    rw [e1]
    simp only [List.map_map, Function.comp_def, widthAt_prefixed hR κ, List.length_map,
      Handler.comap_oracle]
    refine bind_congr fun xs => bind_congr fun _ => bind_congr fun ys => bind_congr fun _ => ?_
    refine foldlM_zip_sim (m := m) hW _ _ _ ?_ _ _ _
    intro rc y s
    simp only [bind_assoc, writeRef_prefixed hR κ hW]
  | .invoke .., env, sA => by
    simp only [Node.prefixed, Node.run, LawfulFailure.failure_bind]

private theorem runAll_sim (orc : String → String) (H : Handler m) :
    ∀ (ns : List Node) (env : String → ℕ) (sA : Store),
      Node.runAll R κ H (Node.prefixedAll p orc ns) env (sW ++ sA.prefixed p) =
        Node.runAll A κ (H.comap orc) ns env sA >>= fun s => pure (sW ++ s.prefixed p)
  | [], env, sA => by simp [Node.prefixedAll, Node.runAll]
  | n :: ns, env, sA => by
    simp only [Node.prefixedAll, Node.runAll, run_sim orc H n env sA, bind_assoc,
      LawfulFailure.pure_eq, pure_bind]
    congr 1; funext s
    have ih := runAll_sim orc H ns env s
    simp only [LawfulFailure.pure_eq] at ih
    exact ih
end

end Run

section Public

set_option linter.overlappingInstances false

variable {m : Type → Type} [Monad m] [LawfulMonad m] [Alternative m] [LawfulFailure m]

/-- The simulation: the renamed node runs in `R` as the node runs in `A`. -/
theorem Node.run_prefixed {R A : Implementation} {p : String} (orc : String → String)
    (hR : HostsBuffers R A p) (κ : ℕ) (H : Handler m) (n : Node) (env : String → ℕ)
    (sW sA : Store) (hW : ∀ e ∈ sW, Fresh p e.1) :
    Node.run R κ H (n.prefixed p orc) env (sW ++ sA.prefixed p) =
      Node.run A κ (H.comap orc) n env sA >>= fun s => pure (sW ++ s.prefixed p) :=
  run_sim hR κ hW orc H n env sA

private theorem foldl_put_prefixed (p : String) :
    ∀ (ins : List String) (xs : List (Array ℕ)) (s : Store),
      ((ins.map (p ++ ·)).zip xs).foldl (fun s (b, x) => s.put b x) (s.prefixed p) =
        ((ins.zip xs).foldl (fun s (b, x) => s.put b x) s).prefixed p
  | [], _, s => rfl
  | _ :: _, [], s => rfl
  | b :: ins, x :: xs, s => by
    simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
    rw [Store.prefixed_put]
    exact foldl_put_prefixed p ins xs _

private theorem initStore_prefixed (A : Implementation) (p : String) (orc : String → String)
    (κ : ℕ) (ins : List String) (xs : List (Array ℕ)) :
    (A.prefixed p orc).initStore κ (ins.map (p ++ ·)) xs = (A.initStore κ ins xs).prefixed p := by
  unfold Implementation.initStore
  rw [← foldl_put_prefixed]
  congr 1
  simp only [Implementation.prefixed, Store.prefixed, List.map_map, Function.comp_def,
    Buffer.prefixed]
  rfl

private theorem algorithm?_prefixed (A : Implementation) (p : String) (orc : String → String)
    (alg : String) :
    (A.prefixed p orc).algorithm? alg = (A.algorithm? alg).map (Algorithm.prefixed p orc) := by
  simp only [Implementation.algorithm?, Implementation.prefixed, List.find?_map]
  rfl

private theorem inputsFit_prefixed (A : Implementation) (p : String) (orc : String → String)
    (κ : ℕ) : ∀ (ins : List String) (xs : List (Array ℕ)),
    (A.prefixed p orc).inputsFit κ (ins.map (p ++ ·)) xs = A.inputsFit κ ins xs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | b :: ins, x :: xs => by
    have h := inputsFit_prefixed A p orc κ ins xs
    simp only [Implementation.inputsFit, List.map_cons, List.zip_cons_cons, List.all_cons] at h ⊢
    rw [h, A.hostsBuffers_prefixed p orc b]
    cases A.buffer? b <;> rfl

theorem Implementation.run_prefixed (A : Implementation) (p : String) (orc : String → String)
    (κ : ℕ) (H : Handler m) (alg : String) (xs : List (Array ℕ)) :
    (A.prefixed p orc).run κ H alg xs = A.run κ (H.comap orc) alg xs := by
  cases h : A.algorithm? alg with
  | none =>
    rw [Implementation.run_of_algorithm?_none _ _ _ (by rw [algorithm?_prefixed, h]; rfl),
      Implementation.run_of_algorithm?_none _ _ _ h]
  | some a =>
    rw [Implementation.run_of_algorithm? _ _ _ (by rw [algorithm?_prefixed, h]; rfl),
      Implementation.run_of_algorithm? _ _ _ h]
    have hbody : (A.prefixed p orc).body (a.prefixed p orc) = (A.body a).prefixed p orc :=
      Node.expand_prefixed p orc A.subcircuits a.body
    have hs : (A.prefixed p orc).sizeEnv κ = A.sizeEnv κ := rfl
    have hrun := Node.run_prefixed orc (A.hostsBuffers_prefixed p orc) κ H (A.body a)
      (A.sizeEnv κ) [] (A.initStore κ a.inputs xs) (by simp)
    simp only [List.nil_append] at hrun
    rw [hbody, hs]
    simp only [Algorithm.prefixed, List.length_map]
    refine bind_congr fun _ => ?_
    rw [inputsFit_prefixed]
    refine bind_congr fun _ => ?_
    rw [initStore_prefixed, hrun, bind_assoc]
    refine bind_congr fun s => ?_
    simp only [LawfulFailure.pure_eq, pure_bind]
    refine mapM_map_congr _ _ _ ?_ a.outputs
    intro b
    have := get_prefixed (m := m) (sW := []) (p := p) (by simp) s b
    rw [List.nil_append] at this
    exact this

end Public

end SigabaNeo.Circuit
