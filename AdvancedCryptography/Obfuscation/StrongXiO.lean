import Obfuscation.StrongXiO.strongXiO

/-!
# The strong XiO primitive in the plain model

Import this module for `SigabaNeo.Primitives.strongXiO`. The declaration lives in
`strongXiO.lean` to match its case-sensitive DSL name. The lemmas below reduce the
functionality game to pointwise proof obligations and expose the family-wide requirements.
-/

namespace SigabaNeo.Primitives.strongXiO

variable (p : ℕ → Params) (γ : Set.Ico (0 : ℝ) 1) (impl : ℕ → Impl strongXiO.sig)
  (I : ℕ → OracleImpl 0)

open SigabaNeo.DSL

/-- Perfect correctness on each source and input suffices for the DSL game, including
its checks for malformed output. The hypothesis ranges over the actual output law. -/
theorem functionality_of_support
    (h : ∀ κ (C : (p κ).Desc) (x : Cslib.BitString (p κ).n),
      ∀ o ∈ ((impl κ).run .Obf (bits (DSL.unary κ)) [bits C]).support,
        ∃ c, o = [bits c] ∧ (p κ).CorrectAt C x c) :
    (strongXiO p γ []).prop .Functionality .none impl I := by
  intro κ
  let obf (C : (p κ).Desc) : AlgCall (BitVec (p κ).width) :=
    AlgCall.ofImpl (impl κ) .Obf (bits (DSL.unary κ)) [bits C]
  change PrLe 1 (Prog.recv fun b : (p κ).Desc × Cslib.BitString (p κ).n ↦
    Drawable.prog (obf b.1) fun c ↦ Prog.ret (¬ (p κ).CorrectAt b.1 b.2 c)) _ _ 0
  refine PrLe.of_forall_inputs
    (fun _ ↦ Prog.closed_drawable_call _ (fun _ ↦ Prog.closed_ret _)) rfl le_rfl ?_
  rintro ⟨C, x⟩ _
  unfold DSL.prob
  rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr, ENNReal.toReal_zero]
  rw [Set.disjoint_left]
  intro e he hwin
  simp only [Prog.drain_drawable_call, PMF.mem_support_bind_iff] at he
  obtain ⟨o, ho, he⟩ := he
  obtain ⟨c, rfl, hc⟩ := h κ C x o ho
  simp only [Prog.decodeOuts_single, HasBits.fromBits_bits, Prog.drain_ret,
    PMF.support_pure, Set.mem_singleton_iff] at he
  subst e
  simp [Result.event, hc] at hwin

/-- The indistinguishability experiment uses exactly the output of the submitted graph. -/
theorem indistinguishability_iff :
    (strongXiO p γ []).prop .Indistinguishability .none impl I ↔
      Indistinguishable p (fun κ C ↦
        out1 (impl κ) .Obf (DSL.bits (DSL.unary κ)) [DSL.bits C]) := by
  constructor
  · intro h
    obtain ⟨_, hsec⟩ := h 0
    exact hsec
  · exact fun h _ ↦ ⟨rfl, h⟩

/-- The input size for polynomial time includes the serialized source description. -/
theorem polynomialTime_iff :
    (strongXiO p γ []).prop .PolynomialTime .none impl I ↔
      PolynomialTime p (fun κ ↦ ((impl κ).program .Obf).cost) :=
  ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- Time is the cost of the implementation's obfuscator, including its description. -/
theorem efficiency_iff :
    (strongXiO p γ []).prop .Efficiency .none impl I ↔
      Efficient p γ (fun κ ↦ ((impl κ).program .Obf).cost) :=
  ⟨fun h ↦ h 0, fun h _ ↦ h⟩

end SigabaNeo.Primitives.strongXiO
