import PE.ExpLUT.Practical.Correctness.Route

/-! The coefficient formula of FinitePE.lut agrees with the subgroup
lookup identity on the actual composite modulus. The inverse used by
the executable is valid because the width is a power of two. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

theorem q_odd (h : p.AlgOK) : Odd p.q := by
  have hp : ∀ l ∈ p.qPrimes, Odd l := by
    intro l hl
    have he := (h.2.1.2.2.2.2.2.2 l (List.mem_append_left _ hl)).2.2
    rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd l (dvd_mul_right 2 p.n), he]
  unfold Params.q
  generalize p.qPrimes = L at hp ⊢
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    exact (hp a (by simp)).mul (ih fun d hd => hp d (by simp [hd]))

theorem binary_width (h : p.AlgOK) : (∃ b : ℕ, p.W = 2^b) ∧ 2*p.W ∣ p.n := by
  obtain ⟨⟨d,hn⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,hd,_⟩ := h
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show p.W ∣ 2^d by rw [← hn]; exact (dvd_mul_left _ _).trans hd)
  exact ⟨⟨b,hb⟩,hd⟩

/-- The output of each step is a monomial except at the final step,
where the representation changes to a constant polynomial. -/
def codeValue (F : FinitePE.BP p) (i : Fin F.depth) (j : ℕ) : RingOf p :=
  if i.val+1 = F.depth then (F.lookup i j : RingOf p) else monoX p.n ^ F.lookup i j

def coeff (F : FinitePE.BP p) (i : Fin F.depth) (e : ℕ) : R p :=
  ∑ j : Fin p.W,
    let z := F.lookup i j
    let t := group p e * (2*p.n-j.val)
    if i.val+1 = F.depth then Compact.mono t ((z : ZMod p.q) * (p.W : ZMod p.q)⁻¹)
    else Compact.mono (t+z) (p.W : ZMod p.q)⁻¹

def weighted (p : Params) (c : ℕ → RingOf p) (e : ℕ) : RingOf p :=
  algebraMap (ZMod p.q) (RingOf p) (p.W : ZMod p.q)⁻¹ *
    ∑ j ∈ Finset.range p.W, c j * aut p.n (group p e) (monoX p.n ^ (2*p.n-j))

theorem coeff_eq (h : p.AlgOK) (F : FinitePE.BP p) (i : Fin F.depth) (e : ℕ) :
    pol (coeff F i e) = weighted p (codeValue F i) e := by
  rw [coeff, pol_sum, weighted, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [codeValue]
  rw [aut_monoX_pow (GeneratedKey.group_odd h e)]
  split <;> simp only [pol_mono, map_mul, map_natCast, pow_add] <;> ring

theorem interpolate (H : Fits p) (c : ℕ → RingOf p) {u : ℕ} (hu : u < p.W) :
    ∑ e : Fin p.W, weighted p c e * aut p.n (group p e) (monoX p.n ^ u) = c u := by
  obtain ⟨⟨b,hb⟩,h2⟩ := binary_width H.alg
  have hd : p.W ∣ p.n := (dvd_mul_left _ _).trans h2
  have hlt : p.W < p.n := by
    have h := Nat.le_of_dvd H.hn h2
    have hw := W_pos H.alg
    omega
  have hi : (2 : ZMod p.q)^b * (p.W : ZMod p.q)⁻¹ = 1 := by
    have hu : IsUnit (p.W : ZMod p.q) := (ZMod.isUnit_iff_coprime p.W p.q).mpr (by
      rw [hb]
      exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (q_odd H.alg)))
    rw [show (2 : ZMod p.q)^b = (p.W : ZMod p.q) by rw [hb, Nat.cast_pow, Nat.cast_ofNat]]
    exact ZMod.mul_inv_of_unit _ hu
  let E := expRingOf p.n b (p.W : ZMod p.q)⁻¹ hi H.hn (hb ▸ hd) (hb ▸ hlt)
  have Hw : E.W = p.W := hb.symm
  have hl := E.lut_pow (b := b) rfl (by rw [Hw]; exact h2) c (u := u) (by rw [Hw]; exact hu)
  simp only [ExpRing.lutCoef, ExpRing.lutCoefOf, E, expRingOf_n, expRingOf_W,
    expRingOf_X, expRingOf_σ, expRingOf_Winv, ← hb, autσ_of_odd (odd_gGen_pow hd _)] at hl
  simp only [weighted, group, aut_mod_two_n]
  rw [← Fin.sum_univ_eq_sum_range] at hl
  exact hl

theorem lookup_eq (H : Fits p) (F : FinitePE.BP p) (i : Fin F.depth) {u : ℕ} (hu : u < p.W) :
    ∑ e : Fin p.W, pol (coeff F i e) * aut p.n (group p e) (monoX p.n ^ u) =
      codeValue F i u := by
  simp_rw [coeff_eq H.alg]
  exact interpolate H _ hu

theorem lut_form (F : FinitePE.BP p) (i : Fin F.depth) (s : RingOf p) (e j : ℕ) :
    form p s (FinitePE.lut F i e) j = pol (coeff F i e) * msg p s j := by
  change s * pol (negacyclicMul (coeff F i e) (gad p 0 j)) +
    pol (negacyclicMul (coeff F i e) (gad p 1 j)) = _
  rw [pol_mul, pol_mul, msg]
  ring

#print axioms q_odd
#print axioms coeff_eq
#print axioms interpolate
#print axioms lookup_eq
end
end AdvancedEncryption.ExpLUT.Practical.Correctness
