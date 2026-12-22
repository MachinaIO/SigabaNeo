import PE.ExpLUT.Practical.GeneratedKey
import PE.ExpLUT.NegacyclicNorm

/-! Coefficient coordinates, monomials, and bounds on all successful
encryption tapes. Fixed fresh noise limits are enforced before any
ciphertext components are formed. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE BlockSampler
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

section Polynomials
variable {m n : ℕ}

def pol (x : Poly n m) := Negacyclic.ofCoeffs x

@[simp] theorem pol_coeffs (x : Poly n m) : (pol x).coeffs = x := rfl
@[simp] theorem pol_zero : pol (0 : Poly n m) = 0 := rfl
@[simp] theorem pol_add (x y : Poly n m) : pol (x + y) = pol x + pol y := rfl
@[simp] theorem pol_sub (x y : Poly n m) : pol (x - y) = pol x - pol y := rfl
@[simp] theorem pol_neg (x : Poly n m) : pol (-x) = -pol x := rfl
@[simp] theorem pol_mul (x y : Poly n m) :
    pol (negacyclicMul x y) = pol x * pol y := rfl
@[simp] theorem pol_aut (k : ℕ) (x : Poly n m) :
    pol (autCoeffs n k x) = aut n k (pol x) := rfl
@[simp] theorem pol_sum {ι : Type} (s : Finset ι) (x : ι → Poly n m) :
    pol (∑ j ∈ s, x j) = ∑ j ∈ s, pol (x j) := Negacyclic.ofCoeffs_sum s x
theorem pol_smul (c : ZMod m) (x : Poly n m) :
    pol (c • x) = algebraMap (ZMod m) (Negacyclic (ZMod m) n) c * pol x :=
  Algebra.smul_def c (pol x)

theorem pol_mono (e : ℕ) (c : ZMod m) :
    pol (Compact.mono (n := n) e c) =
      algebraMap (ZMod m) (Negacyclic (ZMod m) n) c * monoX n ^ e := by
  rw [← Algebra.smul_def, monoX_pow]
  ext i
  rw [pol_coeffs, Compact.mono, Negacyclic.coeffs_smul, Pi.smul_apply,
    coeffs_mono, monoCoeffs, smul_eq_mul]
  have hi := i.isLt
  have h₁ := Nat.mod_lt e (show 0 < n by omega)
  have h₂ := Nat.mod_lt (e/n) (by decide : 0 < 2)
  have hr : e % (2*n) = e % n + n*(e/n%2) := by rw [mul_comm 2, Nat.mod_mul]
  rcases (show e/n%2 = 0 ∨ e/n%2 = 1 by omega) with h | h <;>
    rw [hr,h] <;> simp only [mul_zero, mul_one, add_zero] <;>
    split_ifs <;> first | omega | ring

theorem aut_const (k : ℕ) (c : ZMod m) :
    aut n k (algebraMap (ZMod m) (Negacyclic (ZMod m) n) c) =
      algebraMap (ZMod m) (Negacyclic (ZMod m) n) c := by
  have he : algebraMap (ZMod m) (Negacyclic (ZMod m) n) c =
      c • (1 : Negacyclic (ZMod m) n) := by rw [Algebra.smul_def, mul_one]
  rw [he]
  change autLin n k _ = _
  rw [map_smul]
  exact congrArg (fun x : Negacyclic (ZMod m) n => c • x) (aut_one_eq k)

theorem act_sub {k : ℕ} (h : Odd k) (x y : Negacyclic (ZMod m) n) :
    aut n k (x-y) = aut n k x - aut n k y := map_sub (autHom n k h) x y

theorem pol_bound (x : Poly n m) {E : ℕ} :
    cnorm (pol x) ≤ E ↔ ∀ i, zabs (x i) ≤ E := cnorm_le_iff _ _

theorem sum_bound {ι : Type} [Fintype ι] (e : ι → Negacyclic (ZMod m) n) {B : ℕ}
    (he : ∀ i, cnorm (e i) ≤ B) :
    cnorm (∑ i, e i) ≤ Fintype.card ι * B := by
  refine (cnorm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)

theorem atD_bound {k : ℕ} (x : Fin k → Poly n m) {E : ℕ}
    (h : ∀ i, cnorm (pol (x i)) ≤ E) (i : ℕ) : cnorm (pol (atD x i)) ≤ E := by
  rw [atD]
  split
  · exact h _
  · rw [pol_zero, cnorm_zero]
    exact Nat.zero_le _

end Polynomials

theorem tau_pos (h : p.AlgOK) : 0 < p.tau := by
  obtain ⟨_,hb,hp,_,_,ht,_⟩ := h
  rw [ht]
  refine Nat.mul_pos (List.length_pos_iff.mpr hb.1) ?_
  unfold Params.digitsPerLimb
  have := hb.2.2.2.1
  exact (Nat.le_div_iff_mul_le hp).mpr (by omega)

theorem W_pos (h : p.AlgOK) : 0 < p.W := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hb,_,hw,_⟩ := h
  rw [hw]
  exact pow_pos (by omega) _

theorem m_pos (h : p.AlgOK) : 0 < m p := Nat.mul_pos (by decide) (tau_pos h)

theorem gad_const (p : Params) (r j : ℕ) :
    pol (gad p r j) = if r = j/p.tau then
      algebraMap (ZMod p.q) (RingOf p) (crtWeight p (j%p.tau)) else 0 := by
  rw [gad]
  split <;> simp [pol_mono]

theorem aut_gad (p : Params) (k r j : ℕ) :
    aut p.n k (pol (gad p r j)) = pol (gad p r j) := by
  rw [gad_const]
  split
  · exact aut_const _ _
  · exact map_zero (autLin p.n k)

def S (p : Params) (s : Big p) := pol (secret p s)

theorem secret_reduce (p : Params) (s : Big p) (j : Fin p.n) :
    secret p s j = ZMod.castHom (show p.q ∣ p.Q from Nat.dvd_mul_left _ _) (ZMod p.q) (s j) := by
  rw [secret, ← map_intCast (ZMod.castHom (show p.q ∣ p.Q from Nat.dvd_mul_left _ _) (ZMod p.q)),
    ZMod.coe_valMinAbs]

theorem S_aut {k : ℕ} (hk : k.Coprime p.n) (s : Big p) :
    S p (autCoeffs p.n k s) = aut p.n k (S p s) := by
  change pol (secret p (autCoeffs p.n k s)) = pol (autCoeffs p.n k (secret p s))
  apply congrArg pol
  funext i
  obtain ⟨j,rfl⟩ := (autPerm hk).surjective i
  simp only [autPerm_apply, secret_reduce, autCoeffs_autPos hk, map_mul, autSign]
  split <;> simp only [map_one, map_neg]

theorem secret_bound [NeZero p.q] (s : Big p) (hs : cnorm (pol s) ≤ 1) :
    cnorm (S p s) ≤ 1 := by
  exact (pol_bound _).mpr (fun i => (zabs_intCast_le _).trans ((pol_bound _).mp hs i))

/-- All six error blocks in ciphertext order. -/
structure Fresh (E : CT p) : Prop where
  anchor : ∀ i, cnorm (pol (E.1 i)) ≤ p.errorCutoff
  message : cnorm (pol E.2.1) ≤ p.errorCutoff
  init : ∀ i, cnorm (pol (E.2.2.1 i)) ≤ p.errorCutoff
  helper : ∀ i, cnorm (pol (E.2.2.2.1 i)) ≤ p.errorCutoff
  top : ∀ i, cnorm (pol (E.2.2.2.2.1 i)) ≤ p.errorCutoff
  compact : ∀ i, cnorm (pol (E.2.2.2.2.2 i)) ≤ p.errorCutoff

theorem ternary {m : ℕ} [NeZero m] (w : List Bool) (offset : ℕ) {u : ℕ}
    (h : bounded w offset 3 = some u) : zabs ((u:ZMod m) - 1) ≤ 1 := by
  obtain ⟨i,_,hi⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hi
  have hu : u < 3 := by
    split at hi
    · cases hi
    · rw [← Option.some.inj hi]
      exact Nat.mod_lt _ (by decide)
  have hz := zabs_intCast_le (q := m) ((u:ℤ) - 1)
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_one] at hz
  exact hz.trans (by omega)

theorem noise_bound {m n : ℕ} [NeZero m] (f : Factors) (σ : ℚ) (w : List Bool)
    (offset B : ℕ) {x : Poly n m}
    (h : noisePoly f n m σ (some B) w offset = some x) :
    cnorm (pol x) ≤ B := by
  rw [noisePoly] at h
  split at h
  · rw [← Option.some.inj h, pol_zero, cnorm_zero]
    exact Nat.zero_le _
  refine (pol_bound _).mpr fun i => ?_
  obtain ⟨z,_,he⟩ := Option.bind_eq_some_iff.mp (GeneratedKey.gather_at _ h i)
  simp only [Option.any, decide_eq_true_eq] at he
  split at he
  · cases he
  · rename_i hnot
    rw [← Option.some.inj he]
    exact (zabs_intCast_le _).trans (by omega)

theorem enc_inputs (H : Fits p) (f : Factors) (x : Attr p) (b : Bool) (K : PK p) (w : List Bool)
    {C : CT p} (hc : enc f x b K w = some C) :
    ∃ s E, C = encrypt K x b s E ∧ cnorm (pol s) ≤ 1 ∧ Fresh E := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  let _ : NeZero p.Q := ⟨H.hQ.ne'⟩
  unfold enc at hc
  obtain ⟨s,hs,hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨A,hA,hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨msg,hm,hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨init,hi,hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨helper,hh,hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨top,ht,hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨c,hc',hc⟩ := Option.bind_eq_some_iff.mp hc
  refine ⟨s,(A,msg,init,helper,top,c),(Option.some.inj hc).symm,?_,?_⟩
  · apply (pol_bound _).mpr
    intro i
    obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp (GeneratedKey.gather_at _ hs i)
    rw [← Option.some.inj he]
    exact ternary _ _ hv
  · exact ⟨fun i => noise_bound _ _ _ _ _ (GeneratedKey.gather_at _ hA i),
      noise_bound _ _ _ _ _ hm,
      fun i => noise_bound _ _ _ _ _ (GeneratedKey.gather_at _ hi i),
      fun i => noise_bound _ _ _ _ _ (GeneratedKey.gather_at _ hh i),
      fun i => noise_bound _ _ _ _ _ (GeneratedKey.gather_at _ ht i),
      fun i => noise_bound _ _ _ _ _ (GeneratedKey.gather_at _ hc' i)⟩

#print axioms pol_mono
#print axioms S_aut
#print axioms enc_inputs
end
end AdvancedEncryption.ExpLUT.Practical.Correctness
