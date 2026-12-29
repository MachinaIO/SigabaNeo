import PE.ExpLUT.Dims

/-!
# Block digits for a shorter state and gadget at a fixed modulus

The base is 2 ^ h. Each column carries one digit of h bits. The same H, secret
dimension and quotient ring are used throughout. The exact column statements
below distinguish an individual gadget from its family of digit encodings.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Wide

open SigabaNeo.Lattices Cslib Dim

/-- The low t base-B digits, with the discarded quotient made explicit. -/
theorem sum_radix_carry (x B t : ℕ) :
    (∑ i ∈ Finset.range t, B ^ i * (x / B ^ i % B)) + B ^ t * (x / B ^ t) = x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, add_assoc, pow_succ, ← Nat.div_div_eq_div_mul,
      mul_assoc (B ^ t) B, ← mul_add, Nat.mod_add_div]
    exact ih

theorem sum_radix {x B t : ℕ} (hx : x < B ^ t) :
    ∑ i : Fin t, B ^ i.val * (x / B ^ i.val % B) = x := by
  rw [← Finset.sum_range (fun i => B ^ i * (x / B ^ i % B))]
  simpa only [Nat.div_eq_of_lt hx, mul_zero, add_zero] using sum_radix_carry x B t

variable {n q : ℕ} [NeZero q]

/-- One coefficient window, starting at the least significant end. -/
def window (h : ℕ) (x : Negacyclic (ZMod q) n) (i : ℕ) : Negacyclic (ZMod q) n :=
  Negacyclic.ofCoeffs fun j => (((x.coeffs j).val / (2 ^ h) ^ i % (2 ^ h) : ℕ) : ZMod q)

theorem window_small (h : ℕ) (x : Negacyclic (ZMod q) n) (i : ℕ) :
    cnorm (window h x i) ≤ 2 ^ h - 1 := by
  rw [cnorm_le_iff]
  intro j
  rw [window, Negacyclic.coeffs_ofCoeffs, ← Int.cast_natCast]
  refine (zabs_intCast_le (q := q) _).trans ?_
  rw [Int.natAbs_natCast]
  exact Nat.le_sub_one_of_lt (Nat.mod_lt _ (by positivity))

/-- A radix-2^h gadget in the original coefficient ring. -/
def gadget (n q h t : ℕ) [NeZero q] (hc : q ≤ 2 ^ (h * t)) :
    GadgetDigits (Negacyclic (ZMod q) n) t where
  g i := algebraMap (ZMod q) _ ((2 ^ h) ^ i.val)
  d x i := window h x i.val
  recompose x := by
    ext j
    simp only [← Algebra.smul_def, Negacyclic.coeffs_sum, Negacyclic.coeffs_smul,
      Finset.sum_apply, Pi.smul_apply, window, smul_eq_mul]
    have hx := (ZMod.val_lt (x.coeffs j)).trans_le hc
    rw [pow_mul] at hx
    have hsum := congrArg (fun z : ℕ => (z : ZMod q)) (sum_radix hx)
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ZMod.natCast_zmod_val] using hsum

theorem g_nat {h t : ℕ} (hc : q ≤ 2 ^ (h * t)) (i : Fin t) :
    ∃ m : ℕ, (gadget n q h t hc).g i = m := by
  refine ⟨(2 ^ h) ^ i.val, ?_⟩
  change algebraMap (ZMod q) (Negacyclic (ZMod q) n) ((2 ^ h) ^ i.val) = _
  rw [← map_natCast (algebraMap (ZMod q) (Negacyclic (ZMod q) n)), Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat]

variable (D : Dims) {h t : ℕ}

/-- No change in the modulus, ring degree or table width. -/
def instanceOf (hc : D.K ≤ h * t) : Setting (Rg D) :=
  let cover := D.q_le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hc)
  canonSetting (expRing D) rfl D.h2 (gadget D.N D.q h t cover) (g_nat cover) (2 ^ h - 1)

theorem table_law (hc : D.K ≤ h * t) : Lemma8 (instanceOf D hc) :=
  let cover := D.q_le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hc)
  lemma8_canon (expRing D) rfl D.h2 (gadget D.N D.q h t cover) (g_nat cover) (2 ^ h - 1)

theorem columns (hc : D.K ≤ h * t) :
    Fintype.card (Col (instanceOf D hc).τ) = 2 * t := by
  change Fintype.card (Col t) = _
  simp [Col]

theorem payload (hc : D.K ≤ h * t) :
    Fintype.card (Dig (instanceOf D hc).τ × Col (instanceOf D hc).τ) = 8 * t ^ 3 := by
  change Fintype.card (Dig t × Col t) = _
  simp only [Dig, Col, Fintype.card_prod, Fintype.card_fin]
  ring

theorem factors (hc : D.K = h * t) :
    Fintype.card (Col (setting D).τ) = h * Fintype.card (Col (instanceOf D hc.le).τ) ∧
    Fintype.card (Dig (setting D).τ × Col (setting D).τ) =
      h ^ 3 * Fintype.card (Dig (instanceOf D hc.le).τ × Col (instanceOf D hc.le).τ) := by
  rw [columns, payload, setting_τ, hc]
  simp only [Dig, Col, Fintype.card_prod, Fintype.card_fin]
  constructor <;> ring

/-- The running state equation is preserved at every intermediate step with
the new width, on any valid inputs to the algebraic evaluator. -/
theorem state (hc : D.K ≤ h * t) {Pos : Type} (F : BP Pos)
    (hF : F.WF (instanceOf D hc).E.W) (pp : EvalPub (instanceOf D hc) Pos)
    (ct : EvalCTData (instanceOf D hc) Pos) {sb : Rg D} {x : Pos → ℕ} (hx : ∀ i, x i < F.nsym)
    {er : EvalErrs (instanceOf D hc) Pos} (hok : EvalOK F pp ct sb x er) :
    ∀ i < F.T, Encodes (instanceOf D hc) (sec sb) (evalPKAt F pp i)
      ((instanceOf D hc).E.X ^ F.state x i • sec sb) (evalErrAt F pp ct x er i)
      (evalCTAt F pp ct i) :=
  encodes_evalAt (table_law D hc) F hF pp ct hx hok

/-- At the final step the same evaluator encodes the predicate value. -/
theorem result (hc : D.K ≤ h * t) {Pos : Type} (F : BP Pos)
    (hF : F.WF (instanceOf D hc).E.W) (pp : EvalPub (instanceOf D hc) Pos)
    (ct : EvalCTData (instanceOf D hc) Pos) {sb : Rg D} {x : Pos → ℕ} (hx : ∀ i, x i < F.nsym)
    {er : EvalErrs (instanceOf D hc) Pos} (hok : EvalOK F pp ct sb x er) :
    Encodes (instanceOf D hc) (sec sb) (evalPK F pp)
      ((F.eval x : Rg D) • sec sb) (evalErr F pp ct x er) (evalCT F pp ct) :=
  encodes_eval (table_law D hc) F hF pp ct hx hok

end AdvancedCryptography.ExpLUT.Wide
