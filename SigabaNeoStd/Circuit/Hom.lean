import SigabaNeoStd.Circuit.Run

/-!
# Runs of circuits commute with monad morphisms

A run of a circuit (`Node.run`) is written once for every monad that can fail. A map `φ` between two
such monads that respects `pure`, `bind` and `failure` (`FailHom`) carries the run in the first
monad to the run in the second, with the handler carried along `φ` (`Node.run_hom`). The
reduction uses it to move the run of the adversary from the monad of `Program.runOracle` to the
monad of its law against the simulated game.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

namespace SigabaNeo.Circuit

/-- A map between monads that can fail, respecting `pure`, `bind` and `failure`. -/
structure FailHom (m m' : Type → Type) [Monad m] [Alternative m] [Monad m'] [Alternative m'] where
  f : ∀ {α : Type}, m α → m' α
  map_pure : ∀ {α : Type} (a : α), f (pure a : m α) = (pure a : m' α)
  map_bind : ∀ {α β : Type} (x : m α) (g : α → m β), f (x >>= g) = f x >>= fun a => f (g a)
  map_failure : ∀ {α : Type}, f (failure : m α) = (failure : m' α)

/-- The handler carried along `φ`. -/
def Handler.hom {m m' : Type → Type} [Monad m] [Alternative m] [Monad m'] [Alternative m']
    (φ : FailHom m m') (H : Handler m) : Handler m' where
  coins n := φ.f (H.coins n)
  oracle o ins outs := φ.f (H.oracle o ins outs)

section Hom

variable {m m' : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
  [Monad m'] [Alternative m'] [LawfulMonad m'] [LawfulFailure m'] (φ : FailHom m m')

/-- `φ` respects the `pure` of the monads (statements are normalized to it with
`LawfulFailure.pure_eq`). -/
theorem FailHom.map_pureM {α : Type} (a : α) :
    φ.f (@Pure.pure m (@Applicative.toPure m (@Monad.toApplicative m _)) α a) =
      @Pure.pure m' (@Applicative.toPure m' (@Monad.toApplicative m' _)) α a := by
  rw [← LawfulFailure.pure_eq, ← LawfulFailure.pure_eq]; exact φ.map_pure a

theorem FailHom.map_guardM (b : Bool) : φ.f (guardM b : m Unit) = guardM b := by
  unfold guardM; split
  · exact φ.map_pure ()
  · exact φ.map_failure

theorem FailHom.map_mapM {α β : Type} (g : α → m β) :
    ∀ l : List α, φ.f (l.mapM g) = l.mapM fun a => φ.f (g a)
  | [] => by simp only [List.mapM_nil]; exact φ.map_pureM []
  | a :: l => by
    simp only [List.mapM_cons, φ.map_bind, φ.map_pureM, FailHom.map_mapM g l]

theorem FailHom.map_foldlM {α β : Type} (g : β → α → m β) :
    ∀ (l : List α) (b : β), φ.f (l.foldlM g b) = l.foldlM (fun b a => φ.f (g b a)) b
  | [], b => by simp only [List.foldlM_nil]; exact φ.map_pureM b
  | a :: l, b => by
    simp only [List.foldlM_cons, φ.map_bind, FailHom.map_foldlM g l]

theorem FailHom.map_get (s : Store) (b : String) :
    φ.f (Store.get s b : m (Array ℕ)) = Store.get s b := by
  unfold Store.get; split
  · exact φ.map_pure _
  · exact φ.map_failure

theorem FailHom.map_readRef (κ : ℕ) (s : Store) (env : String → ℕ) (r : Ref) (c : ℕ) :
    φ.f (readRef κ s env r c : m (List ℕ)) = readRef κ s env r c := by
  simp only [readRef, LawfulFailure.pure_eq, φ.map_bind, φ.map_get, φ.map_guardM, φ.map_pureM]

theorem FailHom.map_writeRef (impl : Implementation) (κ : ℕ) (s : Store) (env : String → ℕ)
    (r : Ref) (xs : List ℕ) :
    φ.f (writeRef impl κ s env r xs : m Store) = writeRef impl κ s env r xs := by
  unfold writeRef
  simp only [φ.map_bind, φ.map_get]
  refine congrArg _ (funext fun a => ?_)
  split
  · simp only [LawfulFailure.pure_eq, φ.map_bind, φ.map_guardM, φ.map_pureM]
  · exact φ.map_failure

variable (impl : Implementation) (κ : ℕ) (H : Handler m)

mutual
/-- The run commutes with `φ`. -/
theorem Node.run_hom : ∀ (n : Node) (env : String → ℕ) (s : Store),
    φ.f (Node.run impl κ H n env s) = Node.run impl κ (H.hom φ) n env s
  | .call op ps ins outs, env, s => by
    rw [Node.run, Node.run]
    simp only [φ.map_bind, φ.map_guardM, φ.map_mapM, φ.map_readRef, φ.map_foldlM,
      φ.map_writeRef]
    rfl
  | .seq ns, env, s => by rw [Node.run, Node.run]; exact Node.runAll_hom ns env s
  | .parallel i n b, env, s => by
    rw [Node.run, Node.run, φ.map_foldlM]
    simp only [Node.run_hom b]
  | .loop i n b, env, s => by
    rw [Node.run, Node.run, φ.map_foldlM]
    simp only [Node.run_hom b]
  | .until i mm stop b, env, s => by
    rw [Node.run, Node.run, φ.map_bind, φ.map_foldlM]
    congr 1
    · congr 1; funext p k
      obtain ⟨s', done⟩ := p
      dsimp only
      split
      · exact φ.map_pure _
      · simp only [φ.map_bind, Node.run_hom b, φ.map_readRef, φ.map_pure]
    · funext p; obtain ⟨s', done⟩ := p; exact φ.map_pure _
  | .copy d src c, env, s => by
    rw [Node.run, Node.run]; simp only [φ.map_bind, φ.map_readRef, φ.map_writeRef]
  | .select d c a b, env, s => by
    rw [Node.run, Node.run]; simp only [φ.map_bind, φ.map_readRef, φ.map_writeRef]
  | .gather d buf x, env, s => by
    rw [Node.run, Node.run]
    simp only [φ.map_bind, φ.map_readRef, φ.map_get]
    refine congrArg _ (funext fun k => congrArg _ (funext fun a => ?_))
    split
    · exact φ.map_writeRef _ _ _ _ _ _
    · exact φ.map_failure
  | .oracle o ins outs, env, s => by
    rw [Node.run, Node.run]
    simp only [φ.map_bind, φ.map_mapM, φ.map_readRef, φ.map_pure, φ.map_guardM, φ.map_foldlM,
      φ.map_writeRef]
    rfl
  | .invoke .., env, s => by rw [Node.run, Node.run]; exact φ.map_failure

theorem Node.runAll_hom : ∀ (ns : List Node) (env : String → ℕ) (s : Store),
    φ.f (Node.runAll impl κ H ns env s) = Node.runAll impl κ (H.hom φ) ns env s
  | [], env, s => by rw [Node.runAll, Node.runAll]; exact φ.map_pure s
  | n :: ns, env, s => by
    rw [Node.runAll, Node.runAll, φ.map_bind, Node.run_hom n]
    simp only [Node.runAll_hom ns]
end

end Hom

end SigabaNeo.Circuit
