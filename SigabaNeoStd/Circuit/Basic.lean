import SigabaNeo.Trusted.Program

/-!
# Shared vocabulary for composing circuit programs

Small definitions used by the composition library (`SigabaNeoStd.Circuit.Compose`):

* `Circuit.Fresh p x`: the name `x` does not start with the prefix `p` (decidable). A host circuit whose
  own buffer names are fresh for `p` can receive the buffers of another circuit renamed with `p`.
* `Circuit.LawfulFailure m`: `failure` absorbs `map` and `bind`. It holds for `OptionT m` (the monad of
  `Program.runOracle`) and for `Circuit.Run` (the monad of `Implementation.runWith`).
* `Circuit.Handler.comap H orc`: the handler that answers the oracle `o` as `H` answers `orc o`.
* `Circuit.Store.prefixed p s`: a store with every buffer name prefixed by `p`.
* `Circuit.Store.withVals s t`: the keys of `s` with the values of `t`, position by position. Running a
  node never changes the keys of a store (`Node.run_withVals`).
* `Circuit.chanName f o`: the oracle name `o` of a program with `ops` channels moved to the channel
  `f i` of a program with `ops'` channels; names that are not channels become `""`, which is not a
  channel either.
-/

namespace SigabaNeo.Circuit

/-! ### Fresh names -/

/-- The name `x` does not start with the prefix `p`. -/
def Fresh (p x : String) : Prop := ¬ p.toList <+: x.toList

instance (p x : String) : Decidable (Fresh p x) :=
  inferInstanceAs (Decidable (¬ p.toList <+: x.toList))

theorem Fresh.append_ne {p x : String} (h : Fresh p x) (y : String) : p ++ y ≠ x := by
  rintro rfl
  exact h (by rw [String.toList_append]; exact List.prefix_append _ _)

theorem Fresh.ne_append {p x : String} (h : Fresh p x) (y : String) : x ≠ p ++ y :=
  fun e => h.append_ne y e.symm

theorem append_left_inj' {p a b : String} : p ++ a = p ++ b ↔ a = b :=
  String.append_right_inj p

/-! ### Monads in which failure is absorbing -/

/-- `failure` absorbs `bind`. Statements of this library write maps as binds with `pure`, because
`[Monad m] [Alternative m]` give two `Functor` instances. -/
class LawfulFailure (m : Type → Type) [instM : Monad m] [instA : Alternative m] : Prop where
  failure_bind : ∀ {α β : Type} (f : α → m β), (failure : m α) >>= f = failure
  /-- The `pure` of the `Alternative` instance (which `pure` and `return` elaborate to when both
  instances are in scope, as in `Node.run`) is the `pure` of the monad. -/
  pure_eq : ∀ {α : Type} (a : α),
    @Pure.pure m (@Applicative.toPure m (@Alternative.toApplicative m instA)) α a =
      @Pure.pure m (@Applicative.toPure m (@Monad.toApplicative m instM)) α a

attribute [simp] LawfulFailure.failure_bind LawfulFailure.pure_eq

instance {m : Type → Type} [Monad m] [LawfulMonad m] : LawfulFailure (OptionT m) where
  failure_bind f := by
    apply OptionT.ext
    simp only [OptionT.run_bind]
    show (Option.elimM (pure none) _ _ : m _) = pure none
    simp [Option.elimM]
  pure_eq _ := rfl

instance {σ : Type} : LawfulFailure (StateT σ Option) where
  failure_bind _ := rfl
  pure_eq _ := rfl

/-! ### Handlers -/

/-- Answer the oracle `o` as `H` answers `orc o`; the coins are those of `H`. -/
def Handler.comap {m : Type → Type} (H : Handler m) (orc : String → String) : Handler m where
  coins := H.coins
  oracle o := H.oracle (orc o)

@[simp] theorem Handler.comap_coins {m : Type → Type} (H : Handler m) (orc : String → String) :
    (H.comap orc).coins = H.coins := rfl

@[simp] theorem Handler.comap_oracle {m : Type → Type} (H : Handler m) (orc : String → String)
    (o : String) : (H.comap orc).oracle o = H.oracle (orc o) := rfl

@[simp] theorem Handler.comap_id {m : Type → Type} (H : Handler m) : H.comap id = H := rfl

/-! ### Stores -/

/-- Every buffer name prefixed by `p`. -/
def Store.prefixed (p : String) (s : Store) : Store := s.map fun e => (p ++ e.1, e.2)

/-- The keys of `s` with the values of `t`, position by position; where `t` is shorter, empty
arrays. It depends only on the keys of `s`. -/
def Store.withVals : Store → Store → Store
  | [], _ => []
  | (x, _) :: s, [] => (x, #[]) :: Store.withVals s []
  | (x, _) :: s, (_, v) :: t => (x, v) :: Store.withVals s t

/-! ### Channel names -/

/-- The oracle name `o` of a program with `ops` channels, moved along `f` to a program with `ops'`
channels. A name that is not a channel becomes `""`, which is not a channel either. -/
def chanName {ops ops' : ℕ} (f : Fin ops → Fin ops') (o : String) : String :=
  match o.toNat? with
  | some i => if h : i < ops then toString (f ⟨i, h⟩).val else ""
  | none => ""

end SigabaNeo.Circuit
