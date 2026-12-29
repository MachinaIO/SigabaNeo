import SigabaNeoStd.Circuit.Ports.Run

/-! # Shared laws of oracle port reads, writes and length checks -/

set_option linter.overlappingInstances false

namespace SigabaNeo.Circuit.Ports

open SigabaNeo.Circuit.Ops Cslib

/-! ### The monad `NB` -/

theorem tail_of_length_one {l : List ℕ} (h : l.length = 1) : l.tail = [] := by
  cases l with
  | nil => simp at h
  | cons x t => simpa using h

private noncomputable def both {α β γ : Type} (f : α → β → NB γ) : Option α → Option β → PMF (Option γ)
  | some a, some b => (f a b).run
  | _, _ => PMF.pure none

private theorem nb_bind_bind {α β γ : Type} (x : NB α) (y : NB β) (f : α → β → NB γ) :
    (x >>= fun a => y >>= fun b => f a b).run =
      x.run.bind fun oa => y.run.bind fun ob => both f oa ob := by
  rw [runB_bind]
  congr 1; funext oa
  cases oa with
  | none => simp [both, PMF.bind_const]
  | some a =>
    simp only [runB_bind]
    congr 1; funext ob
    cases ob <;> rfl

/-- Computations of `NB` commute. -/
theorem nb_bind_comm {α β γ : Type} (x : NB α) (y : NB β) (f : α → β → NB γ) :
    (x >>= fun a => y >>= fun b => f a b) = (y >>= fun b => x >>= fun a => f a b) := by
  apply OptionT.ext
  rw [nb_bind_bind, nb_bind_bind, PMF.bind_comm]
  congr 1; funext ob; congr 1; funext oa
  cases oa <;> cases ob <;> rfl

@[simp] theorem guardM_true' {m : Type → Type} [Monad m] [Alternative m] :
    (guardM true : m Unit) = pure () := rfl

@[simp] theorem guardM_false' {m : Type → Type} [Monad m] [Alternative m] :
    (guardM false : m Unit) = failure := rfl

theorem nb_guard_and (a b : Bool) :
    (guardM (a && b) : NB Unit) = guardM a >>= fun _ => guardM b := by
  cases a <;> cases b <;> simp [guardM]

/-- The elements read have the count asked for. -/
theorem readRef_bind_congr {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m]
    [LawfulFailure m] {β : Type} (κ : ℕ) (s : Store) (env : String → ℕ) (r : Ref) (c : ℕ)
    {f g : List ℕ → m β} (h : ∀ v, v.length = c → f v = g v) :
    (readRef κ s env r c >>= f) = readRef κ s env r c >>= g := by
  unfold readRef
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind]
  congr 1; funext x; congr 1; funext u
  exact h _ (by simp)

variable (A : Implementation) (kA : ℕ)

/-- The shapes of the output regions of an oracle node. -/
def shOut (env : String → ℕ) (outs : List (Ref × Size)) : List (ℕ × ℕ) :=
  outs.map fun (r, c) => (c.eval kA env, widthAt A kA env r)

/-- The adversary's writes of the answer `ans` into its output regions. -/
noncomputable def WR (env : String → ℕ) (outs : List (Ref × Size)) (s : Store) (ans : List Bool) : NB Store :=
  (outs.zip (Program.wordIn (shOut A kA env outs) ans)).foldlM (fun s ((r, c), y) => do
    guardM (y.length = c.eval kA env)
    writeRef A kA s env r y) s

/-- Reading one input region of the adversary's oracle node, with its width check. -/
noncomputable def rdA (env : String → ℕ) (s : Store) (rc : Ref × Size) : NB (List ℕ × ℕ) := do
  let v ← readRef kA s env rc.1 (rc.2.eval kA env)
  guardM (v.all fun x => decide (x < 2 ^ widthAt A kA env rc.1))
  pure (v, widthAt A kA env rc.1)

theorem wordOf_cons_cons (p p' : List ℕ × ℕ) (rest : List (List ℕ × ℕ)) :
    Program.wordOf (p :: p' :: rest) = Program.wordOf [p, p'] := by
  obtain ⟨x, w⟩ := p
  obtain ⟨y, w'⟩ := p'
  cases y <;> rfl

theorem reads_eq (A : Implementation) (kA : ℕ) (env : String → ℕ) (s : Store) {β : Type} :
    ∀ (ins : List (Ref × Size)) (k : List (List ℕ × ℕ) → NB β),
    ((ins.mapM fun (rc : Ref × Size) => do
        return (← (readRef kA s env rc.1 (rc.2.eval kA env) : NB (List ℕ)),
          widthAt A kA env rc.1)) >>= fun xs =>
      guardM (xs.all fun (x, w) => x.all (· < 2 ^ w)) >>= fun _ => k xs) =
      ins.mapM (rdA A kA env s) >>= k
  | [], k => by simp
  | rc :: rest, k => by
    simp only [List.mapM_cons, bind_assoc, pure_bind, rdA]
    congr 1; funext v
    simp only [List.all_cons, nb_guard_and, bind_assoc]
    rw [nb_bind_comm]
    congr 1; funext u
    exact reads_eq A kA env s rest _

theorem length_wordIn' (shapes : List (ℕ × ℕ)) (x : List Bool) :
    (Program.wordIn shapes x).length = shapes.length := by
  cases shapes with
  | nil => rfl
  | cons s rest => simp [Program.wordIn]

theorem mem_support_bind {α β : Type} {x : NB α} {f : α → NB β} {b : β}
    (h : some b ∈ (x >>= f).run.support) : ∃ a, some a ∈ x.run.support ∧ some b ∈ (f a).run.support := by
  rw [runB_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨o, ho, hb⟩ := h
  cases o with
  | none => simp at hb
  | some a => exact ⟨a, ho, hb⟩

theorem mem_support_readRef (κ : ℕ) (s : Store) (env : String → ℕ) (r : Ref) (c : ℕ) {v : List ℕ}
    (h : some v ∈ (readRef κ s env r c : NB (List ℕ)).run.support) : v.length = c := by
  unfold readRef at h
  obtain ⟨a, -, h⟩ := mem_support_bind h
  obtain ⟨u, -, h⟩ := mem_support_bind h
  simp only [runB_pure, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at h
  subst h; simp

theorem mem_support_mapM_rdA (A : Implementation) (kA : ℕ) (env : String → ℕ) (s : Store) :
    ∀ (ins : List (Ref × Size)) (xs : List (List ℕ × ℕ)),
      some xs ∈ (ins.mapM (rdA A kA env s)).run.support →
      List.Forall₂ (fun rc x => x.1.length = rc.2.eval kA env ∧ x.2 = widthAt A kA env rc.1) ins xs
  | [], xs, h => by
    simp only [List.mapM_nil, runB_pure, PMF.support_pure, Set.mem_singleton_iff,
      Option.some.injEq] at h
    subst h; exact List.Forall₂.nil
  | rc :: rest, xs, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨x, hx, h⟩ := mem_support_bind h
    obtain ⟨xs', hxs, h⟩ := mem_support_bind h
    simp only [runB_pure, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at h
    subst h
    refine List.Forall₂.cons ?_ (mem_support_mapM_rdA A kA env s rest xs' hxs)
    unfold rdA at hx
    obtain ⟨v, hv, hx⟩ := mem_support_bind hx
    obtain ⟨u, -, hx⟩ := mem_support_bind hx
    simp only [runB_pure, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at hx
    subst hx
    exact ⟨mem_support_readRef kA s env _ _ hv, rfl⟩

/-- The bits of the first input region of an oracle node. -/
def qBound (A : Implementation) (kA : ℕ) (env : String → ℕ) (ins : List (Ref × Size)) : ℕ :=
  match ins with
  | (r, c) :: _ => c.eval kA env * widthAt A kA env r
  | [] => 0

theorem wordOf_le (A : Implementation) (kA : ℕ) (env : String → ℕ) (ins : List (Ref × Size))
    (xs : List (List ℕ × ℕ))
    (h : List.Forall₂ (fun rc x => x.1.length = rc.2.eval kA env ∧ x.2 = widthAt A kA env rc.1)
      ins xs) : (Program.wordOf xs).length ≤ qBound A kA env ins := by
  cases h with
  | nil => simp [Program.wordOf, qBound]
  | @cons rc x ins' xs' h1 _ =>
    obtain ⟨v, w⟩ := x
    obtain ⟨r, c⟩ := rc
    obtain ⟨hv, hw⟩ := h1
    simp only at hv hw
    have hb : (v.flatMap (Component.bitsBE w)).length = c.eval kA env * widthAt A kA env r := by
      rw [List.length_flatMap]
      simp only [length_bitsBE, List.map_const', List.sum_replicate, smul_eq_mul, hv, hw]
    simp only [qBound, Program.wordOf]
    split
    · rw [← hb]; exact List.length_take_le' _ _
    · rw [hb]

end SigabaNeo.Circuit.Ports
