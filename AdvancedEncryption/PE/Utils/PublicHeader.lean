import PE
import SigabaNeoStd.Machines.Compose.ReplacePrefix
import SigabaNeoStd.Machines.Inline.InitFix

/-! Transport a parameter-specific implementation to a public parameter header. The
adversary sees precisely the public word. The reduction charges the cost of hardwiring it. -/

namespace AdvancedEncryption.PE.PublicHeader

open SigabaNeo

variable (U : Universe) (internal publicP : Params)

def header (p : Params) : List Bool :=
  Turing.MultiTapeTM.frame (Turing.MultiTapeTM.encBits (paramsWord U p))

noncomputable def wrap (M : Machine) : Machine :=
  M.replacePrefix (header U internal) (header U publicP).length

noncomputable def impl (I : Impl sig) : Impl sig where
  machine a := wrap U internal publicP (I.machine a)
  deterministic a h := Machine.deterministic_replacePrefix (I.deterministic a h) _ _

variable (I : Impl sig)

theorem run (a : Alg) (xs : List (List Bool)) :
    (impl U internal publicP I).run a (paramsWord U publicP) xs =
      I.run a (paramsWord U internal) xs := by
  unfold Impl.run
  change ((wrap U internal publicP _).run (header U publicP ++ encodeTuple xs)).map _ =
    ((I.machine a).run (header U internal ++ encodeTuple xs)).map _
  rw [wrap, Machine.run_replacePrefix]

theorem authorized (C : List Bool) (x : U.Attr) :
    Authorized publicP (impl U internal publicP I) C x ↔ Authorized internal I C x := by
  simp only [Authorized, eval, run]

theorem expressive (h : Expressive U internal I) : Expressive U publicP (impl U internal publicP I) :=
  fun r => (h r).imp fun C hC x => (authorized U internal publicP I C x).trans (hC x)

theorem correct (h : ∀ x C, Authorized internal I C x → ∀ μ,
    1 - ((2 : ℝ)^publicP.corrBits)⁻¹ ≤ (decryptLaw U internal I x C μ (U.encMsg μ)).toReal) :
    Correct U publicP (impl U internal publicP I) := by
  intro x C hx μ
  simpa only [decryptLaw, setup, keyGen, enc, dec, run] using
    h x C ((authorized U internal publicP I C x).mp hx) μ

private theorem oracle_eq (ch : List Bool → U.Attr → U.Msg → PMF (List Bool)) :
    oracle publicP (impl U internal publicP I) ch = oracle internal I ch := by
  funext q s
  classical
  have hd (C) (x : U.Attr) : decide (Authorized publicP (impl U internal publicP I) C x) =
      decide (Authorized internal I C x) := by
    by_cases h : Authorized internal I C x
    · simp [h, (authorized U internal publicP I C x).mpr h]
    · have hh := (authorized U internal publicP I C x).not.mpr h
      simp [h, hh]
  simp only [oracle, setup, keyGen, run, hd]

theorem real_eq (A : Machine 3) :
    real U publicP (impl U internal publicP I) A =
      real U internal I (A.fixInput (paramsWord U publicP)) := by
  have he : enc (U := U) publicP (impl U internal publicP I) = enc internal I := by
    funext pk x μ
    simp only [enc, run]
  simp only [real, game, he, oracle_eq, Machine.runWith_fixInput]

theorem simulate_eq (S : Machine) (mpk : List Bool) :
    simulate U publicP (wrap U internal publicP S) mpk = simulate U internal S mpk := by
  unfold simulate
  change ((wrap U internal publicP S).run (header U publicP ++ encodeTuple [mpk])).map _ =
    (S.run (header U internal ++ encodeTuple [mpk])).map _
  rw [wrap, Machine.run_replacePrefix]

theorem ideal_eq (A : Machine 3) (S : Machine) :
    ideal U publicP (impl U internal publicP I) (wrap U internal publicP S) A =
      ideal U internal I S (A.fixInput (paramsWord U publicP)) := by
  simp only [ideal, game, simulate_eq, oracle_eq, Machine.runWith_fixInput]

theorem attributeHiding {bits : ℕ}
    (h : ∃ S : Machine, ∀ A : Machine 3, Admissible U internal I S A → ∀ D : Machine,
      (2 : ℝ)^bits * (Problem.decision ((real U internal I A).map view)
        ((ideal U internal I S A).map view)).gain D ≤ (A.cost + D.cost : ℕ))
    (budget : 2^publicP.secBits * fixFactor (paramsWord U publicP).length ≤ 2^bits) :
    AttributeHiding U publicP (impl U internal publicP I) := by
  obtain ⟨S, hS⟩ := h
  refine ⟨wrap U internal publicP S, ?_⟩
  intro A ha D
  rw [real_eq, ideal_eq]
  simp only [Admissible, real_eq, ideal_eq] at ha
  let F := fixFactor (paramsWord U publicP).length
  let G := (Problem.decision ((real U internal I (A.fixInput (paramsWord U publicP))).map view)
    ((ideal U internal I S (A.fixInput (paramsWord U publicP))).map view)).gain D
  have hf : 1 ≤ F := by change 0 < (_ + 2) * (_ + 1); positivity
  have hcost : (A.fixInput (paramsWord U publicP)).cost + D.cost ≤ F * (A.cost + D.cost) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add (A.cost_fixInput_le _) (Nat.le_mul_of_pos_left _ hf)
  have hg : 0 ≤ G := Problem.gain_nonneg _ _
  have b : (2:ℝ)^publicP.secBits * F ≤ 2^bits := by exact_mod_cast budget
  have hr : (((A.fixInput (paramsWord U publicP)).cost + D.cost : ℕ) : ℝ) ≤ (F:ℝ) * ((A.cost + D.cost : ℕ):ℝ) := by exact_mod_cast hcost
  have bound :=  (mul_le_mul_of_nonneg_right b hg).trans ((hS _ ha D).trans hr)
  change (2:ℝ)^publicP.secBits * G ≤ _
  have hf' : (0:ℝ) < F := by exact_mod_cast (show 0 < F by omega)
  exact (le_of_mul_le_mul_left (by simpa only [mul_left_comm, mul_assoc, mul_comm] using bound) hf')

/-- The two unary parameters in a branching-program header cost at most one
additional bit per index in the pointwise reduction, eventually. -/
theorem eventually_header_budget :
    ∀ᶠ n : ℕ in Filter.atTop, 2^n * fixFactor (4*n+3) ≤ 2^(2*n) := by
  filter_upwards [Filter.eventually_ge_atTop 16] with n hn
  have sq : (4*n+6)^2 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]
      calc
        (4*(n+1)+6)^2 ≤ (4*n+6)^2 * 2 := by nlinarith
        _ ≤ 2^n * 2 := Nat.mul_le_mul_right 2 ih
  have hs : Nat.size (4*n+3+2) ≤ 4*n+3+2 := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [two_mul, pow_add]
  apply Nat.mul_le_mul_left
  apply le_trans _ sq
  unfold fixFactor
  rw [pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

end AdvancedEncryption.PE.PublicHeader
