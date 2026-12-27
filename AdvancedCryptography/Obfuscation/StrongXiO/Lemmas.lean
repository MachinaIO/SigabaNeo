import Obfuscation.StrongXiO

/-! Proof interfaces for the four requirements stated in `Obfuscation.StrongXiO`. -/

namespace SigabaNeo.Primitives.StrongXiO

open SigabaNeo.Crypto Cslib
open scoped NNReal

/-- A malformed circuit is an evaluation error, even when the output width is correct. -/
def Params.CorrectAt (p : Params) (C : p.Desc) (x : BitString p.n) (c : BitVec p.width) : Prop :=
  (p.decode c).map (fun C' ↦ C'.eval Circuits.fullInterpretation x) =
    some ((p.circuit C).eval Circuits.fullInterpretation x)

/-- Equal gate counts and equality on the whole input domain. -/
def Params.Eligible (p : Params) (C₀ C₁ : p.Desc) : Prop :=
  (p.circuit C₀).size = (p.circuit C₁).size ∧
    ∀ x, (p.circuit C₀).eval Circuits.fullInterpretation x =
      (p.circuit C₁).eval Circuits.fullInterpretation x

/-- Definition 3.13. A polynomial-size family sees only the obfuscated description.
Its negligible upper bound must work for every eligible pair at every index. -/
def Indistinguishable (p : ℕ → Params) (obf : (κ : ℕ) → (p κ).Desc → PMF DSL.Bits) : Prop :=
  ∀ D : (κ : ℕ) → BooleanCircuit (p κ).width 1,
    PolynomiallyBounded (fun κ ↦ (D κ).size) →
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ κ (C₀ C₁ : (p κ).Desc), (p κ).Eligible C₀ C₁ →
        |circuitAcceptProb (D κ) (obf κ C₀) - circuitAcceptProb (D κ) (obf κ C₁)| ≤ (ε κ : ℝ)

/-- The randomized obfuscator must run in polynomial time in its input length, as
required in Definition 3.13. The input consists of the unary index and the description. -/
def PolynomialTime (p : ℕ → Params) (cost : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ κ (C : (p κ).Desc), cost κ ≤ c * (κ + (DSL.bits C).length + 1) ^ d

/-- Evaluation reads the index, the public obfuscation and the input. -/
def EvalPolynomialTime (p : ℕ → Params) (cost : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ κ, cost κ ≤ c * (κ + (p κ).width + (p κ).n + 1) ^ d

/-- Definition 3.14. One polynomial bounds the overhead uniformly in the security
parameter and the source circuit. The exponent uses the input length in bits. -/
def Efficient (p : ℕ → Params) (γ : Set.Ico (0 : ℝ) 1) (cost : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ κ (C : (p κ).Desc),
    (cost κ : ℝ) ≤ (2 : ℝ) ^ (γ.val * (p κ).n) *
      (c * ((κ : ℝ) + ((p κ).circuit C).size + 1) ^ d)

variable (p : ℕ → Params) (γ : Set.Ico (0 : ℝ) 1) (impl : ℕ → Impl StrongXiO.sig)
  (I : ℕ → OracleImpl 0)

open SigabaNeo.DSL

/-- The bit order of the DSL's fixed-width words. -/
def word {n : ℕ} (v : BitVec n) : BitString n := fun i ↦ v.getLsbD i

/-- A sufficient evaluation contract on the public decoder's domain. -/
def Evaluates : Prop :=
  ∀ κ (c : BitVec (p κ).width) (x : BitVec (p κ).n) D, (p κ).decode c = some D →
    ∀ o ∈ ((impl κ).run .Eval (bits (DSL.unary κ)) [bits c, bits x]).support,
      ∃ y : BitVec (p κ).m, o = [bits y] ∧ word y = D.eval Circuits.fullInterpretation (word x)

/-- Perfect correctness of the decoded circuit and faithful execution of Eval
suffice for the two actual calls in the game, including the DSL's format checks. -/
theorem functionality_of_support
    (h : ∀ κ (C : (p κ).Desc) (x : BitString (p κ).n),
      ∀ o ∈ ((impl κ).run .Obf (bits (DSL.unary κ)) [bits C]).support,
        ∃ c, o = [bits c] ∧ (p κ).CorrectAt C x c)
    (heval : Evaluates p impl) :
    (StrongXiO p γ []).prop .Functionality .none impl I := by
  intro κ
  let obf (C : (p κ).Desc) : AlgCall (BitVec (p κ).width) :=
    AlgCall.ofImpl (impl κ) .Obf (bits (DSL.unary κ)) [bits C]
  let eval (c : BitVec (p κ).width) (x : BitVec (p κ).n) : AlgCall (BitVec (p κ).m) :=
    AlgCall.ofImpl (impl κ) .Eval (bits (DSL.unary κ)) [bits c, bits x]
  change PrLe 1 (Prog.recv fun b : (p κ).Desc × BitVec (p κ).n ↦
    Drawable.prog (obf b.1) fun c ↦ Drawable.prog (eval c b.2) fun y ↦
      Prog.ret (¬ (p κ).CorrectAt b.1 (word b.2) c ∨
        word y ≠ ((p κ).circuit b.1).eval Circuits.fullInterpretation (word b.2))) _ _ 0
  refine PrLe.of_forall_inputs
    (fun _ ↦ Prog.closed_drawable_call _ (fun _ ↦
      Prog.closed_drawable_call _ (fun _ ↦ Prog.closed_ret _))) rfl le_rfl ?_
  rintro ⟨C, x⟩ _
  unfold DSL.prob
  rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr, ENNReal.toReal_zero]
  rw [Set.disjoint_left]
  intro e he hwin
  rw [Prog.drain_drawable_call, PMF.mem_support_bind_iff] at he
  obtain ⟨o, ho, he⟩ := he
  obtain ⟨c, rfl, hc⟩ := h κ C (word x) o ho
  simp only [Prog.decodeOuts_single, HasBits.fromBits_bits, Prog.drain_drawable_call,
    PMF.mem_support_bind_iff] at he
  obtain ⟨v, hv, he⟩ := he
  have hd := hc
  unfold Params.CorrectAt at hd
  obtain ⟨D, hD, heq⟩ := Option.map_eq_some_iff.mp hd
  obtain ⟨y, rfl, hy⟩ := heval κ c x D hD v hv
  simp only [Prog.decodeOuts_single, HasBits.fromBits_bits, Prog.drain_ret,
    PMF.support_pure, Set.mem_singleton_iff] at he
  subst e
  simp [Result.event, hc, hy.trans heq] at hwin

/-- The indistinguishability experiment uses exactly the output of the submitted graph. -/
theorem indistinguishability_iff :
    (StrongXiO p γ []).prop .Indistinguishability .none impl I ↔
      Indistinguishable p (fun κ C ↦
        out1 (impl κ) .Obf (DSL.bits (DSL.unary κ)) [DSL.bits C]) := by
  constructor
  · intro h
    obtain ⟨_, hsec⟩ := h 0
    exact hsec
  · exact fun h _ ↦ ⟨rfl, h⟩

/-- Both polynomial bounds concern the corresponding submitted program. -/
theorem polynomialTime_iff :
    (StrongXiO p γ []).prop .PolynomialTime .none impl I ↔
      PolynomialTime p (fun κ ↦ ((impl κ).program .Obf).cost) ∧
      EvalPolynomialTime p (fun κ ↦ ((impl κ).program .Eval).cost) :=
  ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- Time is the cost of the implementation's obfuscator, including its description. -/
theorem efficiency_iff :
    (StrongXiO p γ []).prop .Efficiency .none impl I ↔
      Efficient p γ (fun κ ↦ ((impl κ).program .Obf).cost) :=
  ⟨fun h ↦ h 0, fun h _ ↦ h⟩

end SigabaNeo.Primitives.StrongXiO
