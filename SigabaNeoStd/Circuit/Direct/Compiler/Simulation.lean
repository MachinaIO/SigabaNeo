import SigabaNeoStd.Circuit.Direct.Compiler.Store

/-! Extend the simulation through an arbitrary surrounding enable stack.
A disabled segment consumes no interactions and preserves both the store
and the stack. A completed segment returns to exactly the enclosing scope. -/
namespace SigabaNeo.Circuit.Direct.Compiler
set_option autoImplicit false
variable {g : Implementation} {κ ops : Nat} {e : WiringEnv} {s : Store} {R : Locks}
variable {ps qs : List Phase} {z : Store × Stack}

noncomputable abbrev Steps (g : Implementation) (κ ops : Nat) (ps : List Phase) (z : Store × Stack) :
    Exec ops (Store × Stack) := ps.foldlM (Phase.tick g κ Program.handler) z

theorem one_step (p : Phase) :
    Steps g κ ops [p] z = Phase.tick g κ (Program.handler (ops := ops)) z p := by
  simp only [Steps,List.foldlM_cons,List.foldlM_nil,bind_pure]

theorem join_steps (a b : List Phase) :
    Steps g κ ops (a ++ b) z = (Steps g κ ops a z >>= Steps g κ ops b) :=
  List.foldlM_append

def Simulates (g : Implementation) (κ : Nat) (P : Store → Prop) (ps : List Phase)
    (s : Store) (y : Exec ops Store) : Prop :=
  ∀ (fs : Stack) (u : Store × Stack → Tree ops) (v : Store → Tree ops),
    (∀ t, P t → u (t,fs) = v t) →
    finish (Steps g κ ops ps (s,fs)) u = finish (if enabled fs then y else pure s) v

namespace Simulates
variable {P Q : Store → Prop} {x : Exec ops Store} {f : Store → Exec ops Store}

theorem skip (hs : P s) : Simulates g κ P [] s (pure s : Exec ops Store) := by
  intro fs u v h
  change finish (pure (s,fs)) u = _
  simp [h _ hs]

theorem action {p : Phase} (hp : (match p with
    | .enter | .advance .. | .leave => false
    | _ => true) = true) (hs : P s)
    (h : Related P (p.run g κ Program.handler s) x) :
    Simulates g κ P (Plan.one p).phases s x := by
  intro fs u v he
  have tick : p.tick g κ (Program.handler (ops := ops)) (s,fs) =
      if enabled fs then (p.run g κ Program.handler s >>= fun t => pure (t,fs))
      else pure (s,fs) := by
    cases p <;> first | rfl | contradiction
  change finish (Steps g κ ops [p] (s,fs)) u = _
  rw [one_step,tick]
  split
  · rw [finish_bind]
    exact h _ _ (fun t ht => by rw [finish_pure,he _ ht])
  · rw [finish_pure,finish_pure,he _ hs]

theorem bind (h : Simulates g κ P ps s x) (k : ∀ t, P t → Simulates g κ Q qs t (f t)) :
    Simulates g κ Q (ps ++ qs) s (x >>= f) := by
  intro fs u v he
  rw [join_steps,finish_bind]
  have h' := h fs (fun z => finish (Steps g κ ops qs z) u)
    (fun t => finish (if enabled fs then f t else pure t) v) (fun t ht => k t ht fs u v he)
  rw [h']
  cases enabled fs <;> simp [finish_bind]

theorem imp (h : Simulates g κ P ps s x) (he : ∀ t, P t → Q t) :
    Simulates g κ Q ps s x :=
  fun fs u v h' => h fs u v fun t ht => h' t (he t ht)

end Simulates

def Compiles (g : Implementation) (κ ops : Nat) (b : Node) : Prop :=
  ∀ (e : WiringEnv) (R : Locks), Free R (writes b) → ∀ s, Bounded g κ e R s →
    Simulates g κ (Bounded g κ e R) ((emit g κ library b).make e).phases s
      (b.run g κ (Program.handler (ops := ops)) e s)

theorem loop_ok (i : String) (b : Node) (hi : stable g i = true) (hb : Compiles g κ ops b)
    (free : Free R (writes b)) (js : List Nat) (hs : Bounded g κ e R s) :
    Simulates g κ (Bounded g κ e R)
      (js.flatMap fun j => ((emit g κ library b).make (bindVar e i j)).phases) s
      (js.foldlM (fun t j => b.run g κ (Program.handler (ops := ops)) (bindVar e i j) t) s) := by
  induction js generalizing s with
  | nil => exact .skip hs
  | cons j js ih =>
    rw [List.flatMap_cons,List.foldlM_cons]
    refine (hb _ R free _ ((Bounded.bindVar_iff hi j).mpr hs)).bind fun t ht => ?_
    exact ih ((Bounded.bindVar_iff hi j).mp ht)

end SigabaNeo.Circuit.Direct.Compiler
