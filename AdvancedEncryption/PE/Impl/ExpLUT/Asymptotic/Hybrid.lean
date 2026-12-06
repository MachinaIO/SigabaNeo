import PE.Impl.ExpLUT.Asymptotic.KeyBounds
import PE.Impl.ExpLUT.AH.Flood

/-! # Trapdoor and hybrid error bounds for the growing parameters -/

namespace AdvancedEncryption.ExpLUT.Asymptotic

open SigabaNeo SigabaNeo.Lattices Cslib Cslib.Probability Prog
open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram
open scoped ENNReal

private theorem one_short (D : Dims) : (norm D).nrm 1 ≤ 1 := by
    rw [nrm, cnorm_le_iff]; intro i
    change zabs (if (i : ℕ) = 0 then (1 : ZMod D.q) else 0) ≤ 1
    split_ifs
    · exact zabs_one_le
    · simp [zabs_zero]

theorem sim_shift (n : ℕ) (x : Pos → ℕ) (P : PubData (setting (dims n)) (Wb (dims n)) (Jh (dims n)))
    (zr : PrI (setting (dims n)) Pos → Wb (dims n) → Bool) (core : Core (setting (dims n)) (Wb (dims n)) (Jh (dims n)))
    (fl : FloodV (setting (dims n)) Pos) (C : List Bool) (y : Fin (setting (dims n)).E.W → Rg (dims n))
    (p : PIdx (Wb (dims n)) (Jh (dims n)) (setting (dims n)).τ (setting (dims n)).E.W) :
    cnorm (simTrap (helperMap (dims n)) (view2 (helperMap (dims n)) wSt P x zr core fl).1 (bpOf (Prog.progOf C))
      (simKey (helperMap (dims n)) (view2 (helperMap (dims n)) wSt P x zr core fl).1 (bpOf (Prog.progOf C))
        (view2 (helperMap (dims n)) wSt P x zr core fl).2 x (ExpLUT.progOf zr)) (gadDec y) p) ≤
      2^shiftBits n := by
  have h1 := one_short (dims n)
  have hD : 1 ≤ (setting (dims n)).gfac := le_trans (by norm_num) (gfac_bounds n).1
  have hR := matBnd_simKey (helperMap (dims n)) h1 hD (view2 (helperMap (dims n)) wSt P x zr core fl).1
    (bpOf (Prog.progOf C)) (view2 (helperMap (dims n)) wSt P x zr core fl).2 x
    (progBnd_progOf (J := Jh (dims n)) (norm (dims n)) h1 zr)
  have hs := rowBnd_simTrap (helperMap (dims n)) h1 hD (view2 (helperMap (dims n)) wSt P x zr core fl).1
    (bpOf (Prog.progOf C)) hR (gadDec y) p
  rw [nrm] at hs
  refine hs.trans (le_trans ?_ (sim_shift_le n 16 le_rfl))
  set B := (stepBound (setting (dims n)) 1 1 1)^[16] 1
  have hv := vBound_iterate_le (S := (setting (dims n))) (gfac_bounds n).1 (max B 1) (setting (dims n)).b
  have hmax : max B 1 + 1 ≤ B + 2 := by omega
  show (setting (dims n)).E.W * (setting (dims n)).τ * ((setting (dims n)).E.n * (vBound (setting (dims n)))^[(setting (dims n)).b] (max B 1)) ≤
    (setting (dims n)).E.W * (setting (dims n)).τ * (setting (dims n)).E.n * ((setting (dims n)).gfac ^ (setting (dims n)).b * (B + 2))
  rw [mul_assoc ((setting (dims n)).E.W * (setting (dims n)).τ)]
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
  calc (vBound (setting (dims n)))^[(setting (dims n)).b] (max B 1) ≤ (setting (dims n)).gfac ^ (setting (dims n)).b * (max B 1 + 1) := by omega
    _ ≤ (setting (dims n)).gfac ^ (setting (dims n)).b * (B + 2) := Nat.mul_le_mul_left _ hmax


theorem real_cov (n : ℕ) : RealCovW (dims n) (keyBox n) := by
  intro v hv C _ x' hx' y
  obtain ⟨-, -, hT⟩ := mem_support_setupLawW hv
  exact cover n x' hx' _ fun j => real_shift n v.2.T (fun w c => bin_short _ _ (hT w c)) y j

theorem sim_cov (n : ℕ) : SimCovW (dims n) (keyBox n) := by
  intro x P zr core fl C _ x' hx' y
  exact cover n x' hx' _ fun j => sim_shift n x P zr core fl C y j

private abbrev u (n : ℕ) := n+1

/-- Each degree-three count in the hybrid contributes at most 60 bits per index. -/
theorem columns (n : ℕ) :
    2 * (dims n).K + 16*(2*(dims n).K) + (16+22)*(8*(dims n).K^3) + 1 ≤ 2^(60*u n) := by
  let K := (dims n).K
  have hK : 1 ≤ K := (dims n).K_pos
  have hk3 : K^3 ≤ 2^(48*u n) := by
    have h := Nat.pow_le_pow_left (gadget_bits_le n) 3
    rwa [← pow_mul, show 16*(n+1)*3 = 48*u n by dsimp [u]; omega] at h
  have hk : K ≤ K^3 := by nlinarith [Nat.pow_le_pow_right hK (show 1 ≤ 3 by decide)]
  have hc : 2*K + 16*(2*K) + (16+22)*(8*K^3) + 1 ≤ 2^9 * 2^(48*u n) := by norm_num at *; omega
  exact hc.trans ((by rw [← pow_add]; apply Params.pow_le_pow'; dsimp [u]; omega) : _ ≤ _)

theorem mbar_split (n r : ℕ) (hr : r ≤ 3) :
    r * ((dims n).K * (dims n).N) + 2*(204*u n) ≤ (dims n).mb := by
  have h := Nat.mul_le_mul_right ((dims n).K*(dims n).N) hr
  rw [Nat.mul_comm (dims n).K (dims n).N] at h ⊢
  change _ ≤ 3*((dims n).N*(dims n).K) + 408*(n+1)
  dsimp [u]; omega

theorem card_images (n r : ℕ) : Fintype.card (Fin r → Rg (dims n)) ≤ 2^(r*((dims n).K*(dims n).N)) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.mul_comm r, pow_mul]
  exact Nat.pow_le_pow_left (Params.card_negacyclic_le _ _ (dims n).q_le) _

theorem card_pri (n : ℕ) : Fintype.card (PrI (setting (dims n)) Pos) ≤ 2^(60*u n) := by
  refine le_trans ?_ (columns n)
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]
  simp only [Fintype.card_prod, Fintype.card_fin]
  exact card_PrI_gen _

theorem delta_one (n : ℕ) : delta1 (setting (dims n)) (Wb (dims n)) Pos ≤ ((2 : ℝ≥0∞)^(144*u n))⁻¹ := by
  unfold delta1
  rw [Fintype.card_fin]
  exact (lhl_term_le (a := 204*u n) (k := 60*u n) (card_images n 2) (mbar_split n 2 (by decide))
    (card_pri n) (by dsimp [u]; omega)).trans (inv_pow_mono (by omega))

theorem delta_five (n : ℕ) : delta5 (setting (dims n)) (Wb (dims n)) Pos ≤ ((2 : ℝ≥0∞)^(144*u n))⁻¹ := by
  unfold delta5
  rw [Fintype.card_fin]
  exact (lhl_term_le (a := 204*u n) (k := 60*u n) (card_images n 3) (mbar_split n 3 (by decide))
    (card_pri n) (by dsimp [u]; omega)).trans (inv_pow_mono (by omega))

set_option maxRecDepth 4096 in
theorem delta_trap (n : ℕ) : deltaT (setting (dims n)) (Wb (dims n)) ≤ ((2 : ℝ≥0∞)^(144*u n))⁻¹ := by
  unfold deltaT
  rw [Fintype.card_fin (setting (dims n)).τ, Fintype.card_fin (dims n).mb]
  apply le_trans _ (inv_pow_mono (a := 144*u n) (b := 204*u n - 16*u n + 1) (by dsimp [u]; omega))
  exact lhl_term_le (a := 204*u n) (k := 16*u n) (card_images n 2) (mbar_split n 2 (by decide))
    (gadget_bits_le n) (by dsimp [u]; omega)


private theorem m_bound (n : ℕ) : (dims n).mb ≤ 2^(43*u n) := by
  have h := Params.pow_mul_le' (degree_bits_le n) (gadget_bits_le n) (show 24*(n+1)+16*(n+1)=40*u n by dsimp [u]; omega)
  have hu : 408*u n ≤ 2^(40*u n) :=
    (Params.pow_mul_le' (show 408 ≤ 2^9 by decide) (Nat.lt_two_pow_self.le : u n ≤ 2^u n) rfl).trans
      (Params.pow_le_pow' (by dsimp [u]; omega))
  have h4 : (dims n).mb ≤ 2^2 * 2^(40*u n) := by
    change 3*((dims n).N*(dims n).K)+408*u n ≤ _
    change (dims n).N*(dims n).K ≤ _ at h
    change 3*((dims n).N*(dims n).K)+408*u n ≤ _
    exact (Nat.add_le_add (Nat.mul_le_mul_left 3 h) hu).trans_eq (by ring)
  exact h4.trans ((by rw [← pow_add]; apply Params.pow_le_pow'; dsimp [u]; omega) : _ ≤ _)

private theorem sample_bound (n : ℕ) :
    2*(dims n).mb + 400*(dims n).K + 1000*(dims n).K^3 + 10 ≤ 2^(63*u n) := by
  have hm := (m_bound n).trans (Params.pow_le_pow' (show 43*u n ≤ 48*u n by omega))
  have hk : (dims n).K ≤ 2^(48*u n) := (gadget_bits_le n).trans (Params.pow_le_pow' (show 16*(n+1) ≤ 48*u n by dsimp [u]; omega))
  have hk3 : (dims n).K^3 ≤ 2^(48*u n) := by
    have h := Nat.pow_le_pow_left (gadget_bits_le n) 3
    rwa [← pow_mul, show 16*(n+1)*3 = 48*u n by dsimp [u]; omega] at h
  have hc : 2*(dims n).mb + 400*(dims n).K + 1000*(dims n).K^3 + 10 ≤ 2^11*2^(48*u n) := by
    have := Nat.one_le_two_pow (n := 48*u n)
    omega
  exact hc.trans ((by rw [← pow_add]; apply Params.pow_le_pow'; dsimp [u]; omega) : _ ≤ _)

private theorem draw_error (n c : ℕ) (hc : c ≤ 2^(63*u n)) :
    (c : ℝ≥0∞)*epsU (dims n) ≤ ((2:ℝ≥0∞)^(144*u n))⁻¹ := by
  rw [epsU, ← mul_assoc]
  have h := Params.pow_mul_le' hc (degree_bits_le n) (show 63*u n + 24*(n+1) = 87*u n by dsimp [u]; omega)
  have h' : (c : ℝ≥0∞) * (dims n).N ≤ (2:ℝ≥0∞)^(87*u n) := by exact_mod_cast h
  exact (mul_le_mul_left h' _).trans (two_pow_mul_inv_le (by change _ ≤ modulusBits n; unfold modulusBits u; omega))

private theorem three_errors (n : ℕ) :
    let x := ((2:ℝ≥0∞)^(144*u n))⁻¹
    epsSetup (dims n) ≤ x ∧ epsCT (dims n) ≤ x ∧ epsRed (dims n) ≤ x := by
  let K := (dims n).K
  let M := (dims n).mb
  have b := sample_bound n
  have h (c : ℕ) (hc : c ≤ 2*M + 400*K + 1000*K^3 + 10) := draw_error n c (hc.trans b)
  have h1 := h (2*M + 213*K + 608*K^3 + 2) (by omega)
  have h2 := h (M + 123*K + 304*K^3 + 1) (by omega)
  have h3 := h (M + 89*K + 1) (by omega)
  have hb : (dims n).b = 22 := rfl
  dsimp only
  refine ⟨le_trans (le_of_eq ?_) h1, le_trans (le_of_eq ?_) h2, le_trans (le_of_eq ?_) h3⟩
  all_goals
    simp only [epsSetup, epsCT, epsRed, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      hb, w8_len, K, M]
    push_cast
    ring

noncomputable def floodError (n : ℕ) : ℝ≥0∞ :=
  floodCount (setting (dims n)) Pos * (((dims n).N * ((dims n).mb*16) : ℕ) / ((2^floodBits n : ℕ) : ℝ≥0∞))

set_option maxRecDepth 4096 in
theorem flooding (n : ℕ) :
    ∀ eb ∈ (iidLaw (cbdR (dims n) 16) (BCol (Wb (dims n)) (setting (dims n)).τ)).support,
      ∀ zr : PrI (setting (dims n)) Pos → Wb (dims n) → Bool,
        CloseTo ((floodLaw (setting (dims n)) Pos (floodR (dims n) (floodBits n))).map (· + floodShift eb zr))
          (floodLaw (setting (dims n)) Pos (floodR (dims n) (floodBits n))) (floodError n) := by
  intro eb heb zr
  have h := hflood_floodRing (Wb := Wb (dims n)) (Pos := Pos) (S := setting (dims n)) (norm (dims n)) (nrm (dims n)) (2^floodBits n) (cbd_short (dims n)) eb heb zr
  have law (D : Dims) (e : ℕ) : floodR D e = floodRing D.N D.q (2^e) := rfl
  rw [law, floodError]
  have eqCard : Fintype.card (Wb (dims n)) = (dims n).mb := Fintype.card_fin _
  rw [eqCard] at h
  convert h using 1

theorem flooding_le (n : ℕ) : floodError n ≤ ((2:ℝ≥0∞)^(144*u n))⁻¹ := by
  have hc : floodCount (setting (dims n)) Pos ≤ 2^(60*u n) := by
    rw [floodCount_eq]
    change 22 * (2 * (2 * (dims n).K) * (dims n).K) * (2 * (dims n).K) +
      16 * (2*(dims n).K) + 16 * (2 * (2 * (dims n).K) * (dims n).K) * (2 * (dims n).K) + 2*(dims n).K ≤ _
    exact (floodCount_gen _).trans (columns n)
  apply natCast_mul_div_le_inv_pow
  exact (Params.pow_mul_le' (Params.pow_mul_le' hc (Params.pow_mul_le' (degree_bits_le n)
    (Params.pow_mul_le' (m_bound n) (le_refl (2^4)) rfl) rfl) rfl) (le_refl (2^(144*u n))) rfl).trans
    (Params.pow_le_pow' (by unfold floodBits u; omega))

theorem stat_le (n : ℕ) : statW (dims n) (floodError n) ≤ ((2:ℝ≥0∞)^(2*n+2))⁻¹ := by
  let x := ((2:ℝ≥0∞)^(144*u n))⁻¹
  obtain ⟨hs,hc,hr⟩ := three_errors n
  have hf := flooding_le n
  have h1 := delta_one n
  have h5 := delta_five n
  have ht := delta_trap n
  unfold statW statW0
  calc _ ≤ x + (x+x+x+x+x) + (x+x) + (x+x) := by gcongr
       _ ≤ 2^4 * x := by norm_num; ring_nf; gcongr; norm_num
       _ ≤ _ := two_pow_mul_inv_le (by dsimp [u]; omega)

theorem stat_budget (n : ℕ) : 4*(2:ℝ)^(2*n)*(statW (dims n) (floodError n)).toReal^2 ≤ 1 := by
  have h := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (pow_ne_zero _ two_ne_zero)) (stat_le n)
  rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, pow_add] at h
  have hh := pow_le_pow_left₀ ENNReal.toReal_nonneg h 2
  have ht : 1 ≤ (2:ℝ)^(2*n) := one_le_pow₀ (by norm_num)
  calc _ ≤ 4*(2:ℝ)^(2*n)*(((2:ℝ)^(2*n)*2^2)⁻¹)^2 := by gcongr
       _ ≤ 1 := by field_simp; nlinarith

end AdvancedEncryption.ExpLUT.Asymptotic
