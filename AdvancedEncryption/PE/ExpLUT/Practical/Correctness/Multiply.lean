import PE.ExpLUT.Practical.Correctness.Companion

/-! The ciphertext uses both halves of the RNS decomposition. Precisely
the omitted half of the public row is supplied by the compact products.
The argument is per live column and holds for arbitrary input matrices. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

def mulBound (p : Params) (E : ℕ) :=
  grow p E + p.tau * grow p (dcBound p) + p.errorCutoff

def symbolError (K : PK p) (C : CT p) (a j : ℕ) (s z ν : RingOf p) :=
  s * pol ((toPublic K).top a j) + pol (bottom K C a j) - ν * msg p z j

def HasSymbol (K : PK p) (C : CT p) (a : ℕ) (s z ν : RingOf p) :=
  ∀ j, j < m p → cnorm (symbolError K C a j s z ν) ≤ p.errorCutoff

/-- Only the first half of the contraction appears in the public matrix. -/
theorem published_product (K : PK p) (C : CT p) (a j : ℕ) (A : Pair p) (s : RingOf p) :
    form p s (multiply K C a A).1 j =
    publicRow (fun i => form p s A.1 i) ((toPublic K).top a j) +
      ∑ d : Fin p.tau, form p s
        (product p (companion K C a j d).1 A.1) (p.tau+d.val) := by
  simp only [form, multiply, Compact.mulPK, pol_add, pol_sum, pol_mul, publicRow,
    companion, add_mul, mul_add, mul_assoc, Finset.mul_sum, Finset.sum_add_distrib]
  unfold pol
  ring

theorem private_product (K : PK p) (C : CT p) (a j : ℕ) (A : Pair p) :
    pol ((multiply K C a A).2 j) =
    dots p (fun i => pol (A.2 i)) ((toPublic K).top a j) (bottom K C a j) +
      ∑ d : Fin p.tau, pol (product p (fun _ => (companion K C a j d).2) A.1 0
        (p.tau+d.val)) := by
  simp only [multiply, pol_add, pol_sum, pol_mul, Finset.sum_add_distrib]
  rfl

def correction (K : PK p) (C : CT p) (a j : ℕ) (A : Pair p) (s : RingOf p) (d : Fin p.tau) :=
  dots p (error p (companion K C a j d) s s (pol (Compact.dec p d (bottom K C a j))))
    (A.1 0 (p.tau+d.val)) (A.1 1 (p.tau+d.val))

theorem omitted_row (h : p.AlgOK) (K : PK p) (C : CT p) (a j : ℕ) (A : Pair p)
    (s : RingOf p) :
    ∑ d, correction K C a j A s d =
      (∑ d : Fin p.tau, pol (product p (fun _ => (companion K C a j d).2) A.1 0
        (p.tau+d.val))) -
      (∑ d : Fin p.tau, form p s
        (product p (companion K C a j d).1 A.1) (p.tau+d.val)) +
      publicRow (fun d => form p s A.1 (p.tau+d.val)) (bottom K C a j) := by
  rw [publicRow, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [correction, ← error_product h, mul_comm (pol (Compact.dec p d _))]
  rfl

theorem multiply_error (h : p.AlgOK) (K : PK p) (C : CT p) (a j : ℕ) (A : Pair p)
    (s z μ ν : RingOf p) :
    error p (multiply K C a A) s z (μ*ν) j =
      dots p (error p A s s μ) ((toPublic K).top a j) (bottom K C a j) +
        (∑ d, correction K C a j A s d) - μ * symbolError K C a j s z ν := by
  have e : error p A s s μ = fun i => μ * msg p s i +
      (pol (A.2 i) - form p s A.1 i) := funext fun i => add_comm _ _
  rw [e, dots_linear, dots_sub, dots_msg h, omitted_row h, error,
    published_product, private_product, symbolError]
  unfold dots
  ring

theorem mono_bound (e : ℕ) (x : RingOf p) :
    cnorm (monoX p.n ^ e * x) ≤ cnorm x := by
  exact AdvancedEncryption.ExpLUT.cnorm_mul_monoX_pow_le e x

/-- A monomial plaintext preserves the coefficient bound on the incoming
slot error at both ordinary and changing-secret multiplications. -/
theorem multiply_enc (H : Fits p) (K : PK p) (x : Attr p) (b : Bool)
    (s : Big p) (E : CT p) (hs : cnorm (pol s) ≤ 1) (he : Fresh E)
    {a : ℕ} (ha : a < p.ell+(p.B-1)*p.r) (A : Pair p) (z ν : RingOf p) (u L : ℕ)
    (hA : Encoded p A (aut p.n (mask p a) (S p s)) (aut p.n (mask p a) (S p s))
      (monoX p.n ^ u) L)
    (hC : HasSymbol K (encrypt K x b s E) a (aut p.n (mask p a) (S p s)) z ν) :
    Encoded p (multiply K (encrypt K x b s E) a A) (aut p.n (mask p a) (S p s))
      z (monoX p.n ^ u * ν) (mulBound p L) := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  intro j hj
  rw [multiply_error H.alg, mulBound]
  refine (cnorm_sub_le _ _).trans (Nat.add_le_add
    ((cnorm_add_le _ _).trans (Nat.add_le_add (dots_bound H.alg _ _ _ hA) ?_))
    ((mono_bound (p := p) _ _).trans (hC j hj)))
  exact (sum_bound (ι := Fin p.tau) _ (B := grow p (dcBound p)) fun d =>
    dots_bound H.alg _ _ _ (companion_enc H K x b s E hs he ha hj d.isLt)).trans_eq
      (by rw [Fintype.card_fin])

#print axioms omitted_row
#print axioms multiply_error
#print axioms multiply_enc
end
end AdvancedEncryption.ExpLUT.Practical.Correctness
