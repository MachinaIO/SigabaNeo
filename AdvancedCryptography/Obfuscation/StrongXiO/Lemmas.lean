import Obfuscation.StrongXiO

/-! Proof interfaces for the requirements stated in `Obfuscation.StrongXiO`. -/

namespace SigabaNeo.Primitives.StrongXiO

open SigabaNeo.DSL

variable (p : ℕ → Params) (γ : Set.Ico (0 : ℝ) 1) (impl : ℕ → Impl StrongXiO.sig)
  (I : ℕ → OracleImpl 0) (t₁ t₂ : Size .bound)

/-- Perfect correctness of the submitted programs: every obfuscation is a well-formed word,
and on it `Eval` returns the output of the source circuit on every input. -/
def Correct : Prop :=
  ∀ κ (C : (p κ).Desc), ∀ o ∈ ((impl κ).run .Obf (bits (DSL.unary κ)) [bits C]).support,
    ∃ c : BitVec (p κ).width, o = [bits c] ∧ ∀ x : BitVec (p κ).n,
      ∀ o' ∈ ((impl κ).run .Eval (bits (DSL.unary κ)) [bits c, bits x]).support,
        ∃ y : BitVec (p κ).m, o' = [bits y] ∧ word y = (p κ).run C x

/-- Definition 3.14. One polynomial bounds the overhead uniformly in the security
parameter and the source circuit. The exponent uses the input length in bits. -/
def Efficient (cost : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ κ (C : (p κ).Desc),
    (cost κ : ℝ) ≤ (2 : ℝ) ^ (γ.val * (p κ).n) *
      (c * ((κ : ℝ) + ((p κ).circuit C).size + 1) ^ d)

/-- Evaluation reads the index, the public obfuscation and the input. -/
def EvalPolynomialTime (cost : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ κ, cost κ ≤ c * (κ + (p κ).width + (p κ).n + 1) ^ d

/-- Perfect correctness meets every correctness target, even though the adversary chooses
the input after seeing the obfuscation. -/
theorem functionality_of_correct (h : Correct p impl) :
    (StrongXiO p γ t₁ t₂ []).prop .Functionality .none impl I := by
  refine PrLeInv.of_prLe (δ := fun _ => 0) (fun κ => ?_) fun ε _ =>
    Filter.Eventually.of_forall fun κ => by unfold Size.bound; positivity
  let obf (C : (p κ).Desc) : AlgCall (BitVec (p κ).width) :=
    AlgCall.ofImpl (impl κ) .Obf (bits (DSL.unary κ)) [bits C]
  let eval (c : BitVec (p κ).width) (x : BitVec (p κ).n) : AlgCall (BitVec (p κ).m) :=
    AlgCall.ofImpl (impl κ) .Eval (bits (DSL.unary κ)) [bits c, bits x]
  change PrLe 1 (Prog.recv fun C : (p κ).Desc ↦ Drawable.prog (obf C) fun c ↦ Prog.give c
    (Prog.recv fun x : BitVec (p κ).n ↦ Drawable.prog (eval c x) fun y ↦
      Prog.ret (word y ≠ (p κ).run C x))) _ (Ext.of Oracle.none (I κ)) 0
  refine PrLe.of_two_rounds rfl (fun w r hr => ?_) le_rfl fun w ν _ => ?_
  · -- After the first message the script declares no oracle and waits once more.
    simp only [Prog.recvK] at hr
    rcases hw : (fromBits w : Option (p κ).Desc) with _ | C <;> simp only [hw] at hr
    · simp at hr; subst hr; exact ⟨rfl, rfl, nofun⟩
    · simp only [Prog.advance_drawable_call, PMF.mem_support_bind_iff] at hr
      obtain ⟨o, -, hr⟩ := hr
      split at hr
      · simp only [Prog.advance_give, Prog.advance_recv, PMF.pure_map, PMF.support_pure,
          Set.mem_singleton_iff] at hr
        subst hr
        refine ⟨rfl, rfl, fun k₂ hk x => ?_⟩
        cases hk
        exact recvK_closed (fun _ => Prog.closed_drawable_call _ fun _ => Prog.closed_ret _) x
      · simp [Prog.advance] at hr; subst hr; exact ⟨rfl, rfl, nofun⟩
  · -- No end of the game is an error.
    unfold DSL.prob
    rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr, ENNReal.toReal_zero]
    rw [Set.disjoint_left]
    intro e he hwin
    simp only [twoRoundEnd, Prog.recvK, PMF.mem_support_bind_iff] at he
    obtain ⟨r, hr, he⟩ := he
    rcases hw : (fromBits w : Option (p κ).Desc) with _ | C <;> simp only [hw] at hr
    · simp at hr; subst hr; simp at he; subst he; simp [Result.event] at hwin
    · simp only [Prog.advance_drawable_call, PMF.mem_support_bind_iff] at hr
      obtain ⟨o, ho, hr⟩ := hr
      obtain ⟨c, rfl, hc⟩ := h κ C o ho
      simp only [Prog.decodeOuts_single, HasBits.fromBits_bits, Prog.advance_give,
        Prog.advance_recv, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      simp only [Prog.recv, PMF.mem_support_bind_iff] at he
      obtain ⟨xw, -, he⟩ := he
      simp only [Prog.recvK] at he
      rcases hx : (fromBits xw : Option (BitVec (p κ).n)) with _ | x <;> simp only [hx] at he
      · simp at he; subst he; simp [Result.event] at hwin
      · simp only [Prog.drain_drawable_call, PMF.mem_support_bind_iff] at he
        obtain ⟨o', ho', he⟩ := he
        obtain ⟨y, rfl, hy⟩ := hc x o' ho'
        simp only [Prog.decodeOuts_single, HasBits.fromBits_bits, Prog.drain_ret,
          PMF.support_pure, Set.mem_singleton_iff] at he
        subst he
        simp [Result.event, hy] at hwin

/-- Time is the cost of the implementation's obfuscator, including its description. -/
theorem efficiency_iff :
    (StrongXiO p γ t₁ t₂ []).prop .Efficiency .none impl I ↔
      Efficient p γ (fun κ ↦ ((impl κ).program .Obf).cost) :=
  ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- The polynomial bound concerns the submitted evaluation program. -/
theorem evalPolynomialTime_iff :
    (StrongXiO p γ t₁ t₂ []).prop .EvalPolynomialTime .none impl I ↔
      EvalPolynomialTime p (fun κ ↦ ((impl κ).program .Eval).cost) :=
  ⟨fun h ↦ h 0, fun h _ ↦ h⟩

end SigabaNeo.Primitives.StrongXiO
