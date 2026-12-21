import PE.ExpLUT.Practical.Correctness.Decompression

/-! An algebraic invariant for the two published rows and the ciphertext row.
Splitting the actual RNS product into its two public-row contractions
accounts for every digit of the live window. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

def form (p : Params) (s : RingOf p) (A : Mat p) (j : ℕ) : RingOf p :=
  s * pol (A 0 j) + pol (A 1 j)

def msg (p : Params) (z : RingOf p) (j : ℕ) : RingOf p :=
  z * pol (gad p 0 j) + pol (gad p 1 j)

/-- The ciphertext and the published rows need only agree over their live columns. -/
def error (p : Params) (A : Pair p) (s z μ : RingOf p) (j : ℕ) : RingOf p :=
  pol (A.2 j) - form p s A.1 j + μ * msg p z j

def Encoded (p : Params) (A : Pair p) (s z μ : RingOf p) (E : ℕ) : Prop :=
  ∀ j, j < m p → cnorm (error p A s z μ j) ≤ E

def grow (p : Params) (E : ℕ) := 2 * p.tau * (p.n * E * (p.betaG / 2))

def dots (p : Params) (f : ℕ → RingOf p) (x y : R p) : RingOf p :=
  publicRow (fun i => f i) x + publicRow (fun i => f (p.tau+i.val)) y

theorem dots_linear (p : Params) (a : RingOf p) (f h : ℕ → RingOf p) (x y : R p) :
    dots p (fun i => a * f i + h i) x y = a * dots p f x y + dots p h x y := by
  simp only [dots, publicRow, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

theorem dots_sub (p : Params) (f h : ℕ → RingOf p) (x y : R p) :
    dots p (fun i => f i - h i) x y = dots p f x y - dots p h x y := by
  simp only [dots, publicRow, sub_mul, Finset.sum_sub_distrib]
  ring

theorem dots_product (p : Params) (C A : Mat p) (r j : ℕ) :
    dots p (fun i => pol (C r i)) (A 0 j) (A 1 j) = pol (product p C A r j) := by
  have e0 (i : Fin p.tau) : i.val / p.tau = 0 := Nat.div_eq_of_lt i.isLt
  have e1 (i : Fin p.tau) : (p.tau + i.val) / p.tau = 1 := by
    rw [Nat.add_div_left _ (Nat.zero_lt_of_lt i.isLt), e0, zero_add]
  rw [product, two_mul p.tau, Fin.sum_univ_add]
  simp only [pol_add, pol_sum, pol_mul, Fin.val_castAdd,
    Fin.val_natAdd, e0, e1, Nat.add_mod_left, Nat.mod_eq_of_lt (Fin.isLt _)]
  rfl

theorem msg_left (p : Params) (z : RingOf p) (i : Fin p.tau) :
    msg p z i = z * publicGadget p i := by
  simp [msg, gad_const, Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt, publicGadget]

theorem msg_right (p : Params) (z : RingOf p) (i : Fin p.tau) :
    msg p z (p.tau+i.val) = publicGadget p i := by
  have e : (p.tau+i.val)/p.tau = 1 := by
    rw [Nat.add_div_left _ (Nat.zero_lt_of_lt i.isLt), Nat.div_eq_of_lt i.isLt, zero_add]
  simp [msg, gad_const, e, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt, publicGadget]

theorem dots_msg (h : p.AlgOK) (z : RingOf p) (x y : R p) :
    dots p (msg p z) x y = z * pol x + pol y := by
  simp only [dots, msg_left, msg_right, gadget_identity h]
  rw [show publicRow (fun i => z * publicGadget p i) x =
    z * publicRow (publicGadget p) x by simp only [publicRow, mul_assoc, Finset.mul_sum]]
  rw [gadget_identity h]
  rfl

theorem dots_error (h : p.AlgOK) (A : Pair p) (s z μ : RingOf p) (x y : R p) :
    dots p (error p A s z μ) x y =
      μ * (z * pol x + pol y) + (dots p (fun i => pol (A.2 i)) x y -
        (s * dots p (fun i => pol (A.1 0 i)) x y + dots p (fun i => pol (A.1 1 i)) x y)) := by
  have e : error p A s z μ = fun i => μ * msg p z i +
      (pol (A.2 i) - form p s A.1 i) := funext fun i => add_comm _ _
  rw [e, dots_linear, dots_sub, dots_msg h]
  unfold form
  rw [dots_linear]

theorem dots_bound [NeZero p.q] (h : p.AlgOK) (f : ℕ → RingOf p) (x y : R p)
    {E : ℕ} (he : ∀ j, j < m p → cnorm (f j) ≤ E) :
    cnorm (dots p f x y) ≤ grow p E := by
  unfold dots grow
  rw [two_mul, add_mul]
  exact (cnorm_add_le _ _).trans (Nat.add_le_add
    (publicRow_bound h _ x fun i => he _ (by unfold m; omega))
    (publicRow_bound h _ y fun i => he _ (by unfold m; omega)))

theorem error_product (h : p.AlgOK) (A : Pair p) (s z μ : RingOf p) (Y : Mat p) (j : ℕ) :
    pol (product p (fun _ => A.2) Y 0 j) - form p s (product p A.1 Y) j +
        μ * form p z Y j = dots p (error p A s z μ) (Y 0 j) (Y 1 j) := by
  rw [dots_error h, dots_product p (fun _ => A.2) Y 0 j, dots_product, dots_product, add_comm]
  rfl

theorem product_bound [NeZero p.q] (h : p.AlgOK) {A : Pair p} {s z μ : RingOf p}
    {E : ℕ} (ha : Encoded p A s z μ E) (Y : Mat p) (j : ℕ) :
    cnorm (pol (product p (fun _ => A.2) Y 0 j) - form p s (product p A.1 Y) j +
      μ * form p z Y j) ≤ grow p E := by
  rw [error_product h]
  exact dots_bound h _ _ _ ha

#print axioms error_product
#print axioms product_bound
end
end AdvancedEncryption.ExpLUT.Practical.Correctness
