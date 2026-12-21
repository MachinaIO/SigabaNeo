import PE.ExpLUT.Practical.Schedule
import PE.ExpLUT.Practical.RnsGadget
import PE.ExpLUT.Practical.Radix
import PE.ExpLUT.Practical.SamplerError
import SigabaNeoStd.Lattices.Decode
import SigabaNeoStd.Lattices.Homomorphic.Norm

/-! Public-row gadget products and phase correctness for the Appendix B key layout. -/
namespace AdvancedEncryption.ExpLUT.Practical.Compact

open Cslib Cslib.Probability SigabaNeo.Lattices SigabaNeo.Foundations
noncomputable section

variable {p : Params}

abbrev RingOf (p : Params) := Negacyclic (ZMod p.q) p.n

/-- The first sum in mulPK, also applied to the corresponding ciphertext row. -/
def publicRow (A : Fin p.tau → RingOf p) (x : R p) : RingOf p :=
  ∑ i, A i * Negacyclic.ofCoeffs (dec p i x)

/-- Public evaluation with the same digits as the omitted-row contribution. -/
theorem publicRow_coeffs (A : Fin p.tau → RingOf p) (x : R p) :
    (publicRow A x).coeffs =
      ∑ i, negacyclicMul (A i).coeffs (dec p i x) := by
  simp only [publicRow, Negacyclic.coeffs_sum, Negacyclic.coeffs_mul]

/-- With c_i = s A_i - μ s G_i + e_i, the first-row product has
payload μ s x. No fresh digit companion enters its error. -/
theorem publicRow_omission (A c e G : Fin p.tau → RingOf p) (x : R p)
    (s μ : RingOf p) (reconstruct : publicRow G x = Negacyclic.ofCoeffs x)
    (enc : ∀ i, c i = s * A i - μ * s * G i + e i) :
    publicRow c x = s * publicRow A x - μ * s * Negacyclic.ofCoeffs x + publicRow e x := by
  rw [← reconstruct]
  simp only [publicRow, enc, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum]

private theorem inner_bound [NeZero p.q] {N a b : ℕ} (A B : Fin N → RingOf p)
    (ha : ∀ i, cnorm (A i) ≤ a) (hb : ∀ i, cnorm (B i) ≤ b) :
    cnorm (∑ i, A i * B i) ≤ N * (p.n * a * b) := by
  refine (cnorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin N, p.n * a * b :=
      Finset.sum_le_sum fun i _ ↦ (cnorm_mul_le _ _).trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (ha i)) (hb i))
    _ = _ := by simp

/-- Compared with transmitting a second set of companions, omission
removes the entire nonnegative contribution of their errors. -/
theorem publicRow_error [NeZero p.q] (e : Fin p.tau → RingOf p) (x : R p)
    {E : ℕ} (he : ∀ i, cnorm (e i) ≤ E)
    (hd : ∀ i : Fin p.tau, cnorm (Negacyclic.ofCoeffs (dec p i x)) ≤ p.betaG / 2)
    (rhsError : ℕ) :
    cnorm (publicRow e x) ≤ p.tau * (p.n * E * (p.betaG / 2)) ∧
    p.tau * (p.n * E * (p.betaG / 2)) ≤
      p.tau * (p.n * E * (p.betaG / 2)) + p.tau * (2 * p.tau * p.n * rhsError) :=
  ⟨inner_bound e _ he hd, Nat.le_add_right _ _⟩

/-- The public gadget reconstructed by the actual tower-major decomposition. -/
def publicGadget (p : Params) (j : Fin p.tau) : RingOf p :=
  algebraMap (ZMod p.q) (RingOf p) (crtWeight p j)

theorem gadget_identity (ok : p.AlgOK) (x : R p) :
    publicRow (publicGadget p) x = Negacyclic.ofCoeffs x := by
  apply Negacyclic.coeffs_injective
  simp only [publicRow, publicGadget, ← Algebra.smul_def, Negacyclic.coeffs_sum,
    Negacyclic.coeffs_smul]
  exact reconstruct_flat ok x

theorem publicRow_exact (ok : p.AlgOK) (A c e : Fin p.tau → RingOf p) (x : R p)
    (s μ : RingOf p)
    (enc : ∀ i, c i = s * A i - μ * s * publicGadget p i + e i) :
    publicRow c x = s * publicRow A x - μ * s * Negacyclic.ofCoeffs x + publicRow e x :=
  publicRow_omission A c e _ x s μ (gadget_identity ok x) enc

theorem publicRow_bound [NeZero p.q] (ok : p.AlgOK) (e : Fin p.tau → RingOf p)
    (x : R p) {E : ℕ} (he : ∀ i, cnorm (e i) ≤ E) :
    cnorm (publicRow e x) ≤ p.tau * (p.n * E * (p.betaG / 2)) := by
  have hg : 0 < p.betaG := by rw [ok.2.2.2.2.1]; positivity
  refine (publicRow_error e x he ?_ 0).1
  intro i
  rw [cnorm_le_iff]
  intro j
  refine (zabs_intCast_le (digit p i x j)).trans ?_
  have := digit_bound p hg i x j
  rw [← Int.natCast_natAbs] at this
  omega

/-- Positive half rounding as used in Compact.program. -/
def payload (q : ℕ) (b : Bool) : ZMod q := (((q+1)/2 * b.toNat : ℕ) : ZMod q)

theorem decode_payload {q : ℕ} [NeZero q] (b : Bool) (e : ZMod q)
    (he : zabs e < (q+2)/4) : decodeZMod q (payload q b + e) = b := by
  have h : 4 * |e.valMinAbs| < (q : ℤ) := by
    unfold zabs at he
    rw [← Int.natCast_natAbs]
    omega
  cases b with
  | false => simp [payload, decodeZMod, not_le.mpr h]
  | true =>
    simp only [payload, Bool.toNat_true, mul_one, decodeZMod, decide_eq_true_eq]
    let z : ℤ := ((q+1)/2 : ℕ) + e.valMinAbs
    have hz : (((q+1)/2 : ℕ) : ZMod q) + e = (z : ZMod q) := by
      simp only [z, Int.cast_add, Int.cast_natCast, ZMod.coe_valMinAbs]
    rw [hz]
    have h₁ := neg_abs_le e.valMinAbs
    have h₂ := le_abs_self e.valMinAbs
    have h₃ : (q : ℤ) ≤ 4*z ∧ 4*z ≤ 3*q := by
      dsimp [z]
      unfold zabs at he
      omega
    by_cases ht : z * 2 ≤ q
    · rw [(ZMod.valMinAbs_spec _ z).mpr ⟨rfl, by omega, ht⟩]
      linarith [le_abs_self z]
    · have hv : (z : ZMod q).valMinAbs = z - q := by
        apply (ZMod.valMinAbs_spec _ _).mpr
        refine ⟨?_, by omega, by omega⟩
        simp
      rw [hv]
      linarith [neg_abs_le (z - q)]

/-- Key validity uses exactly the coefficient equation of Compact.preimage. -/
def validKey (M : KeySystem p) (k : Key p) : Prop :=
  ∀ i, ∑ j, negacyclicMul (M.matrix i j) (k j) = M.target i

theorem cancel_key (M : KeySystem p) (k : Key p) (s : Fin p.W → RingOf p)
    (valid : validKey M k) :
    (∑ j, (∑ i, s i * Negacyclic.ofCoeffs (M.matrix i j)) * Negacyclic.ofCoeffs (k j)) =
    ∑ i, s i * Negacyclic.ofCoeffs (M.target i) := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  congr 1
  apply Negacyclic.coeffsEquiv.injective
  change (∑ j, Negacyclic.ofCoeffs (M.matrix i j) * Negacyclic.ofCoeffs (k j)).coeffs = M.target i
  rw [Negacyclic.coeffs_sum]
  exact valid i

/-- For the actual Appendix B system, only the identity row contributes
to the target, so the cancelled term is exactly the secret times d₁. -/
theorem system_target (P : Public p) (s : Fin p.W → RingOf p) (hw : 0 < p.W) :
    (∑ i, s i * Negacyclic.ofCoeffs ((system P).target i)) =
      s ⟨0, hw⟩ * Negacyclic.ofCoeffs (P.messageRow 0) := by
  rw [Finset.sum_eq_single ⟨0, hw⟩]
  · rfl
  · intro i _ hi
    have hn : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    change s i * Negacyclic.ofCoeffs (if i.val = 0 then P.messageRow 0 else 0) = 0
    rw [ite_eq_right hn]
    exact mul_zero _
  · simp

theorem cancel_system (P : Public p) (k : Key p) (s : Fin p.W → RingOf p)
    (hw : 0 < p.W) (valid : validKey (system P) k) :
    (∑ j, (∑ i, s i * Negacyclic.ofCoeffs ((system P).matrix i j)) *
      Negacyclic.ofCoeffs (k j)) = s ⟨0, hw⟩ * Negacyclic.ofCoeffs (P.messageRow 0) :=
  (cancel_key _ k s valid).trans (system_target P s hw)

/-- Transcript after evaluation. The last two arrays are the error and
predicate terms of equation (4), with the extended Appendix B columns. -/
structure Transcript (p : Params) where
  M : KeySystem p
  k : Key p
  s : Fin p.W → RingOf p
  y : Fin p.keyLength → RingOf p
  κ : Fin p.keyLength → RingOf p
  cm : RingOf p
  d₂ : RingOf p
  em : RingOf p
  error : Fin p.keyLength → RingOf p
  mask : Fin p.keyLength → RingOf p

namespace Transcript
variable (t : Transcript p)

def phase : RingOf p :=
  t.cm - t.d₂ - ∑ j, (t.y j - t.κ j) * Negacyclic.ofCoeffs (t.k j)

def residual : RingOf p :=
  t.em - ∑ j, t.error j * Negacyclic.ofCoeffs (t.k j)

/-- The pre-decryption identities are explicit hypotheses on EvalCT and Enc. -/
structure Encoded (F : ℕ) (b : Bool) : Prop where
  key : validKey t.M t.k
  row : ∀ j, t.y j - t.κ j =
    (∑ i, t.s i * Negacyclic.ofCoeffs (t.M.matrix i j)) - F * t.mask j + t.error j
  msg : t.cm - t.d₂ = (∑ i, t.s i * Negacyclic.ofCoeffs (t.M.target i)) +
    t.em + algebraMap (ZMod p.q) (RingOf p) (payload p.q b)

theorem phase_eq {F : ℕ} {b : Bool} (h : t.Encoded F b) (auth : F = 0) :
    t.phase = algebraMap (ZMod p.q) (RingOf p) (payload p.q b) + t.residual := by
  unfold phase residual
  simp only [h.msg, h.row, auth, Nat.cast_zero, zero_mul, sub_zero, add_mul,
    Finset.sum_add_distrib, cancel_key t.M t.k t.s h.key]
  abel

theorem residual_bound [NeZero p.q] {E B K : ℕ}
    (hm : cnorm t.em ≤ E) (he : ∀ j, cnorm (t.error j) ≤ B)
    (hk : ∀ j, cnorm (Negacyclic.ofCoeffs (t.k j)) ≤ K) :
    cnorm t.residual ≤ E + p.keyLength * (p.n * B * K) :=
  (cnorm_sub_le _ _).trans (Nat.add_le_add hm (inner_bound t.error _ he hk))

theorem decrypt_correct [NeZero p.q] (hn : 0 < p.n) {F : ℕ} {b : Bool}
    (h : t.Encoded F b) (auth : F = 0) (bound : cnorm t.residual < (p.q+2)/4) :
    decodeBit hn t.phase = b := by
  rw [t.phase_eq h auth, decodeBit, Negacyclic.coeffs_add, Pi.add_apply,
    Negacyclic.coeffs_algebraMap, ite_eq_left rfl]
  exact decode_payload b _ ((zabs_coeffs_le_cnorm _ _).trans_lt bound)

/-- Sufficient B.3 budget for the complete extended row, including the
identity block whose error is the negative secret. -/
theorem decrypt_of_bounds [NeZero p.q] (hn : 0 < p.n) {F E B K : ℕ} {b : Bool}
    (h : t.Encoded F b) (auth : F = 0)
    (hm : cnorm t.em ≤ E) (he : ∀ j, cnorm (t.error j) ≤ B)
    (hk : ∀ j, cnorm (Negacyclic.ofCoeffs (t.k j)) ≤ K)
    (budget : E + p.keyLength * (p.n * B * K) < (p.q+2)/4) :
    decodeBit hn t.phase = b :=
  t.decrypt_correct hn h auth ((t.residual_bound hm he hk).trans_lt budget)

end Transcript

/-- Any failure outside the ideal bad event costs at most the total
variation allowance for the entire implementation transcript. -/
theorem practical_correctness [NeZero p.q] (hn : 0 < p.n) (b : Bool) {F : ℕ}
    (auth : F = 0) (impl ideal : PMF (Transcript p)) {δ : ℝ} (hδ : 0 ≤ δ)
    (tv : Probability.CloseTo impl ideal (ENNReal.ofReal δ)) :
    prob impl (fun t ↦ decodeBit hn t.phase ≠ b) ≤
      prob ideal (fun t ↦ ¬ (t.Encoded F b ∧ cnorm t.residual < (p.q+2)/4)) + δ := by
  apply (SamplerError.failure_probability_le _ hδ tv).trans
  apply add_le_add_left
  apply ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
  apply ideal.toOuterMeasure.mono
  intro t fail good
  exact fail (t.decrypt_correct hn good.1 auth good.2)

end
end AdvancedEncryption.ExpLUT.Practical.Compact
