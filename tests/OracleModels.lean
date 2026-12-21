import SigabaNeoStd

/-! Exercise the public PrO and ideal-obfuscation declarations through the std import. -/

namespace SigabaNeo.Tests.OracleModels

open SigabaNeo.DSL SigabaNeo.Foundations Filter

variable (L M n m : ℕ → ℕ)
  (F : (κ : ℕ) → FunctionClass (BitVec (L κ)) (BitVec (M κ)))
  (H : (κ : ℕ) → BitVec κ → BitVec (n κ) → BitVec (m κ))
  (δ : {e : ℕ → ℝ // (∀ κ, 0 ≤ e κ) ∧ ∀ d : ℕ, ∀ᶠ κ in atTop, e κ ≤ 1 / (κ : ℝ) ^ d})
  (p t s : Growth)

example : (PseudorandomOracle n m H p).isPublic = ![true, true] := rfl

-- The same implementation satisfies both laws. After sending the public widths
-- and the handle, the continuation depends on the handle alone, with no key argument.
example (I : ℕ → OracleImpl 2) (h : (PseudorandomOracle n m H p).Holds I) :
    ∃ (perm : ℕ → Bool → Prog Unit) (rest : (κ : ℕ) → Bool → BitVec κ → Prog Unit),
      let input := fun κ ↦ bits (DSL.unary κ)
      let ext := fun κ ↦ Ext.ofImpl 2 ![true, true] (I κ)
      let hidden := fun κ real ↦
        Prog.give (DSL.unary (n κ)) <|
        Prog.give (DSL.unary (m κ)) <|
        Prog.draw (uniform (BitVec κ)) fun k ↦
          Drawable.prog (Call.oracle 0 (bits k) : Call (BitVec κ)) fun hd ↦
            Prog.give hd (rest κ real hd)
      (∀ κ, AdvLeAll 3 (perm κ) (input κ) (ext κ) 0) ∧
        DecisionHard 3 (fun _ _ ↦ 0) hidden input ext p :=
  ⟨_, _, fun κ ↦ h.1 κ, h.2⟩

-- The words given to the machines are the public widths in the declared order.
private theorem width_bitvec (b : ℕ) : (⨆ x : BitVec b, (bits x).length) = b := by
  have hw (x : BitVec b) : (bits x).length = b :=
    List.length_ofFn (f := fun i : Fin b ↦ x.getLsbD i)
  simp only [hw, ciSup_const]

example (κ : ℕ) :
    (IdealObfuscationInPrO L M n m F H δ p t s (fun _ ↦ Bits)).encodeParams κ =
      encodeTuple [bits (DSL.unary κ), bits (DSL.unary (L κ)), bits (DSL.unary (M κ)),
        bits (DSL.unary (n κ)), bits (DSL.unary (m κ))] := by
  rw [← width_bitvec (L κ), ← width_bitvec (M κ), ← width_bitvec (n κ), ← width_bitvec (m κ)]
  rfl

-- The program widths and the PrO widths, as well as the two security targets
-- and the simulator budget, can all differ.
example : IdealObfuscationInPrO L M n m F H δ p t s (fun _ ↦ Bits) =
    IdealObfuscation (fun κ ↦ BitVec (L κ)) (fun κ ↦ BitVec (M κ))
      (fun κ ↦ BitVec (n κ)) (fun κ ↦ BitVec (m κ)) (fun _ ↦ Bits) F δ.val t s
      [IdealObfuscation.mediated (PseudorandomOracle n m H p)] := rfl

-- Select a parameterized PrO from outside the module that declared the problem.
sigaba submission InPrO (L M n m : ℕ → ℕ)
    (F : (κ : ℕ) → FunctionClass (BitVec (L κ)) (BitVec (M κ)))
    (H : (κ : ℕ) → BitVec κ → BitVec (n κ) → BitVec (m κ))
    (δ : {e : ℕ → ℝ // (∀ κ, 0 ≤ e κ) ∧ ∀ d : ℕ, ∀ᶠ κ in atTop, e κ ≤ 1 / (κ : ℝ) ^ d})
    (p t s : Growth) (impl : ℕ → Impl IdealObfuscation.sig 2) :
    IdealObfuscationInPrO L M n m F H δ p t s where
  ObfProg := Bits
  implementation := impl
  cost
    Obf := growth(κ ^ 2)
    Eval := growth(κ ^ 2)
  oracles := [IdealObfuscation.mediated (PseudorandomOracle n m H p)]
  Model assumes nothing
  Correct assumes nothing
  IdealSecure assumes nothing

variable (impl : ℕ → Impl IdealObfuscation.sig 2)

-- The game mediates both channels. Direct calls by honest algorithms retain their
-- declared costs, regardless of the handle, tuple framing or even malformed input.
example : (InPrO L M n m F H δ p t s impl).oracle =
    Oracle.join [IdealObfuscation.mediated (PseudorandomOracle n m H p)] := rfl

example (i : Fin 2) (κ : ℕ) (q : Bits) :
    let O := (InPrO L M n m F H δ p t s impl).oracle
    O.isPublic i = false ∧ O.cost κ (0 : Fin 2) q = 0 ∧ O.cost κ (1 : Fin 2) q = κ + n κ := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl⟩

end SigabaNeo.Tests.OracleModels
