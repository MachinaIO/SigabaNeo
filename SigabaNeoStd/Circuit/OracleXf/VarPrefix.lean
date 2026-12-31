import SigabaNeoStd.Circuit.Run

/-!
# Prefixing the variables of a node

`Node.pfx p n` puts the prefix `p` in front of every variable of `n`: every loop binder, every
variable of a size expression and every variable of an index. Buffer names are unchanged. A
replacement that runs its own code inside an adversary's circuit uses it to make its loop variables
longer than every name of the adversary (`OracleXf.pre`), so that its references never move with a
loop variable of the adversary.

The prefixed node runs as the node itself in the environment read through the prefix
(`Node.run_pfx`), when every buffer it writes has a width that does not depend on the environment
(`Node.writesIn`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

namespace SigabaNeo.Circuit

/-- Prefix every variable of a size expression. -/
def _root_.SigabaNeo.Size.pfx (p : String) : {idx : Size.Kind} → Size idx → Size idx
  | _, .const n => .const n
  | _, .kappa => .kappa
  | _, .var x => .var (p ++ x)
  | _, .add a b => .add (a.pfx p) (b.pfx p)
  | _, .mul a b => .mul (a.pfx p) (b.pfx p)
  | _, .clog2 a => .clog2 (a.pfx p)
  | _, .pow2 a => .pow2 (a.pfx p)
  | _, .nthRoot q a => .nthRoot q (a.pfx p)
  | _, e@(.exponential ..) => e

/-- Prefix every variable of an index. -/
def Index.pfx (p : String) (x : Index) : Index :=
  { base := x.base.pfx p, terms := x.terms.map fun t => (p ++ t.1, t.2.pfx p) }

/-- Prefix every variable of a reference. -/
def Ref.pfx (p : String) (r : Ref) : Ref := { r with idx := r.idx.pfx p }

mutual
/-- Prefix every variable of a node, loop binders included. -/
def Node.pfx (p : String) : Node → Node
  | .call op ps ins outs =>
    .call op (ps.map (Size.pfx p)) (ins.map (Ref.pfx p)) (outs.map (Ref.pfx p))
  | .seq ns => .seq (Node.pfxAll p ns)
  | .parallel i n b => .parallel (p ++ i) (n.pfx p) (Node.pfx p b)
  | .loop i n b => .loop (p ++ i) (n.pfx p) (Node.pfx p b)
  | .until i m s b => .until (p ++ i) (m.pfx p) (s.pfx p) (Node.pfx p b)
  | .copy d s c => .copy (d.pfx p) (s.pfx p) (c.pfx p)
  | .select d c a b => .select (d.pfx p) (c.pfx p) (a.pfx p) (b.pfx p)
  | .gather d buf x => .gather (d.pfx p) buf (x.pfx p)
  | .oracle o ins outs =>
    .oracle o (ins.map fun t => (t.1.pfx p, t.2.pfx p)) (outs.map fun t => (t.1.pfx p, t.2.pfx p))
  | .invoke s sz bufs => .invoke s (sz.map (Size.pfx p)) bufs

/-- `Node.pfx` on a list. -/
def Node.pfxAll (p : String) : List Node → List Node
  | [] => []
  | n :: ns => Node.pfx p n :: Node.pfxAll p ns
end

theorem Node.pfxAll_eq (p : String) (ns : List Node) : Node.pfxAll p ns = ns.map (Node.pfx p) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [Node.pfxAll, ih]

mutual
/-- Every buffer the node writes satisfies `bk`, and the node has no `oracle` node. -/
def Node.writesIn (bk : String → Bool) : Node → Bool
  | .call _ _ _ outs => outs.all fun r => bk r.buf
  | .seq ns => Node.writesInAll bk ns
  | .parallel _ _ b | .loop _ _ b | .until _ _ _ b => Node.writesIn bk b
  | .copy d _ _ | .select d _ _ _ | .gather d _ _ => bk d.buf
  | .oracle .. => false
  | .invoke .. => true

/-- `Node.writesIn` on a list. -/
def Node.writesInAll (bk : String → Bool) : List Node → Bool
  | [] => true
  | n :: ns => Node.writesIn bk n && Node.writesInAll bk ns
end

/-- The environment read through the prefix `p`. -/
def penv (p : String) (env : String → ℕ) : String → ℕ := fun x => env (p ++ x)

theorem _root_.SigabaNeo.Size.eval_pfx (p : String) (κ : ℕ) (env : String → ℕ) :
    ∀ e : Size, (e.pfx p).eval κ env = e.eval κ (penv p env)
  | .const _ | .kappa | .var _ => rfl
  | .add a b => by simp only [Size.pfx, Size.eval, Size.eval_pfx p κ env a, Size.eval_pfx p κ env b]
  | .mul a b => by simp only [Size.pfx, Size.eval, Size.eval_pfx p κ env a, Size.eval_pfx p κ env b]
  | .clog2 a | .pow2 a | .nthRoot _ a => by
    simp only [Size.pfx, Size.eval, Size.eval_pfx p κ env a]

theorem Index.eval_pfx (p : String) (κ : ℕ) (env : String → ℕ) (x : Index) :
    (x.pfx p).eval κ env = x.eval κ (penv p env) := by
  simp only [Index.eval, Index.pfx, Size.eval_pfx, List.map_map, Function.comp_def]
  rfl

theorem bindVar_pfx (p : String) (env : String → ℕ) (i : String) (k : ℕ) :
    penv p (bindVar env (p ++ i) k) = bindVar (penv p env) i k := by
  funext x
  simp only [penv, bindVar, String.append_right_inj]

section Run

variable {m : Type → Type} [Monad m] [LawfulMonad m] [Alternative m]
variable (impl : Implementation) (κ : ℕ) (p : String) (bk : String → Bool)

theorem readRef_pfx (s : Store) (env : String → ℕ) (r : Ref) (c : ℕ) :
    (readRef κ s env (r.pfx p) c : m (List ℕ)) = readRef κ s (penv p env) r c := by
  simp only [readRef, Ref.pfx, Index.eval_pfx]

/-- The width of every buffer whose name satisfies `bk` does not depend on the environment. -/
def WidthFixed : Prop :=
  ∀ x b, impl.buffer? x = some b → bk x = true → ∀ e1 e2 : String → ℕ,
    b.width.eval κ e1 = b.width.eval κ e2

variable {impl κ bk}

theorem writeRef_pfx (hW : WidthFixed impl κ bk) (s : Store) (env : String → ℕ) (r : Ref)
    (hr : bk r.buf = true) (xs : List ℕ) :
    (writeRef impl κ s env (r.pfx p) xs : m Store) = writeRef impl κ s (penv p env) r xs := by
  simp only [writeRef, Ref.pfx, Index.eval_pfx]
  congr 1; funext a
  cases hb : impl.buffer? r.buf with
  | none => rfl
  | some b =>
    simp only
    rw [hW r.buf b hb hr env (penv p env)]

private theorem mapM_zip_pfx {α γ : Type} (f g : α × Ref → m γ)
    (h : ∀ a r, f (a, r.pfx p) = g (a, r)) :
    ∀ (as : List α) (bs : List Ref), (as.zip (bs.map (Ref.pfx p))).mapM f = (as.zip bs).mapM g
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: as, b :: bs => by
    simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, h, mapM_zip_pfx f g h as bs]

private theorem foldlM_zip_pfx {γ : Type} (f g : Store → Ref × γ → m Store) :
    ∀ (bs : List Ref) (cs : List γ) (s : Store),
      (∀ r ∈ bs, ∀ c s, f s (r.pfx p, c) = g s (r, c)) →
      ((bs.map (Ref.pfx p)).zip cs).foldlM f s = (bs.zip cs).foldlM g s
  | [], _, s, _ => by simp
  | _ :: _, [], s, _ => by simp
  | b :: bs, c :: cs, s, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.foldlM_cons,
      h b List.mem_cons_self c s]
    congr 1; funext s'
    exact foldlM_zip_pfx f g bs cs s' fun r hr => h r (List.mem_cons_of_mem _ hr)

variable (H : Handler m) (hW : WidthFixed impl κ bk)
include hW

mutual
/-- **The prefixed node runs as the node in the environment read through the prefix.** -/
theorem Node.run_pfx :
    ∀ (n : Node) (env : String → ℕ) (s : Store), n.writesIn bk = true →
      Node.run impl κ H (n.pfx p) env s = Node.run impl κ H n (penv p env) s
  | .call op ps ins outs, env, s, hn => by
    simp only [Node.writesIn, List.all_eq_true] at hn
    simp only [Node.pfx, Node.run, List.length_map, List.map_map, Function.comp_def,
      Size.eval_pfx]
    congr 1; funext _
    congr 1
    · exact mapM_zip_pfx p _ _ (fun q r => readRef_pfx κ p s env r _) _ _
    funext xs
    congr 1; funext _; congr 1; funext _; congr 1; funext cs; congr 1; funext _
    refine foldlM_zip_pfx p _ _ _ _ _ ?_
    intro r hr y s
    exact writeRef_pfx p hW s env r (hn r hr) y
  | .seq ns, env, s, hn => by
    simp only [Node.writesIn] at hn
    simp only [Node.pfx, Node.run]
    exact Node.runAll_pfx ns env s hn
  | .parallel i n b, env, s, hn => by
    simp only [Node.writesIn] at hn
    simp only [Node.pfx, Node.run, Size.eval_pfx]
    congr 1; funext s k
    rw [Node.run_pfx b _ s hn, bindVar_pfx]
  | .loop i n b, env, s, hn => by
    simp only [Node.writesIn] at hn
    simp only [Node.pfx, Node.run, Size.eval_pfx]
    congr 1; funext s k
    rw [Node.run_pfx b _ s hn, bindVar_pfx]
  | .until i mm stop b, env, s, hn => by
    simp only [Node.writesIn] at hn
    simp only [Node.pfx, Node.run, Size.eval_pfx]
    congr 1
    congr 1; funext x k
    split
    · rfl
    · simp only [Node.run_pfx b _ _ hn, readRef_pfx, bindVar_pfx]
  | .copy d src c, env, s, hn => by
    simp only [Node.writesIn] at hn
    simp only [Node.pfx, Node.run, readRef_pfx, Size.eval_pfx, writeRef_pfx p hW _ _ d hn]
  | .select d c a b, env, s, hn => by
    simp only [Node.writesIn] at hn
    simp only [Node.pfx, Node.run, readRef_pfx, writeRef_pfx p hW _ _ d hn]
    congr 1; funext x
    split <;> simp only [readRef_pfx]
  | .gather d buf x, env, s, hn => by
    simp only [Node.writesIn] at hn
    simp only [Node.pfx, Node.run, readRef_pfx, writeRef_pfx p hW _ _ d hn]
  | .oracle .., _, _, hn => by simp [Node.writesIn] at hn
  | .invoke .., env, s, _ => by simp only [Node.pfx, Node.run]

/-- `Node.run_pfx` on a list. -/
theorem Node.runAll_pfx :
    ∀ (ns : List Node) (env : String → ℕ) (s : Store), Node.writesInAll bk ns = true →
      Node.runAll impl κ H (Node.pfxAll p ns) env s = Node.runAll impl κ H ns (penv p env) s
  | [], env, s, _ => by simp only [Node.pfxAll, Node.runAll]
  | n :: ns, env, s, hn => by
    simp only [Node.writesInAll, Bool.and_eq_true] at hn
    simp only [Node.pfxAll, Node.runAll, Node.run_pfx n env s hn.1]
    congr 1; funext s'
    exact Node.runAll_pfx ns env s' hn.2
end

end Run

end SigabaNeo.Circuit
