import PE.ExpLUT.RunEncMathLoops
import PE.ExpLUT.RunDecWords
import PE.ExpLUT.RunDecAlg

/-!
# The ciphertext buffer at the end of `enc` is the scheme's ciphertext

With the samples drawn from the coins `r` of `Enc`, the ciphertext buffer at the end of `enc`
(`ctFinal`) lists the ring elements of `encrypt … r` (`ctFinal_ctList`). Each block is compared
with the scheme through the values of `PE.ExpLUT.RunEncMathLoops` and the positions of
`PE.ExpLUT.RunDecWords`.
-/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo SigabaNeo.Lattices Dim Matrix
open AdvancedCryptography.PE.BranchingProgram

noncomputable section

variable (D : Dims)

/-! ### Arithmetic of positions -/

theorem div_mod_of {a b n : ℕ} (hb : b < n) : (a * n + b) / n = a ∧ (a * n + b) % n = b := by
  have hn : 0 < n := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem colIdx_div' (c : Col D.K) : Arch.colIdx c / D.K = c.1 :=
  (div_mod_of c.2.isLt).1

theorem colIdx_mod' (c : Col D.K) : Arch.colIdx c % D.K = c.2 :=
  (div_mod_of c.2.isLt).2

theorem colIdx_lt' (c : Col D.K) : Arch.colIdx c < 2 * D.K := Arch.colIdx_lt c

theorem nC2_eq : nC2 D = C2 D := rfl
theorem nCD_eq' : nCD D = CD D := by simp only [nCD, CD]; ring
theorem nAD_eq' : nAD D = AD D := by simp only [nAD, AD]; ring
theorem nM4_eq : nM4 D = M4 D := rfl
theorem CD_eq : CD D = 2 * D.K * (2 * D.K) * (2 * D.K) := by simp only [CD]; ring

theorem cdIdx_eq (j ri c : Col D.K) :
    Arch.cdIdx j ri c = (Arch.colIdx j * (2 * D.K) + Arch.colIdx ri) * (2 * D.K) + Arch.colIdx c := by
  simp only [Arch.cdIdx, nC2]; ring

theorem cdIdx_lt' (j ri c : Col D.K) : Arch.cdIdx j ri c < CD D := by
  have := Arch.cdIdx_lt j ri c; rwa [nCD_eq'] at this

theorem adIdx_zero (j ri c : Col D.K) : Arch.adIdx 0 j ri c = Arch.cdIdx j ri c := by
  simp [Arch.adIdx, Arch.cdIdx]

theorem adIdx_one (j ri c : Col D.K) : Arch.adIdx 1 j ri c = CD D + Arch.cdIdx j ri c := by
  simp only [Arch.adIdx, Arch.cdIdx, nC2, CD, Fin.val_one]; ring

/-! ### The ring operations at a position -/

variable {D}

theorem vecMatF_two (mp : ℕ → Rg D) (n : ℕ) (x : ℕ → Rg D) (o c : ℕ) :
    vecMatF D mp 2 n x o c = x 0 * mp (o + c) + x 1 * mp (o + (n + c)) := by
  simp [vecMatF, Finset.sum_range_succ]

theorem vecMatF_one (mp : ℕ → Rg D) (n : ℕ) (x : ℕ → Rg D) (o c : ℕ) :
    vecMatF D mp 1 n x o c = x 0 * mp (o + c) := by
  simp [vecMatF]

theorem vecMul_two {ι : Type} (v : Fin 2 → Rg D) (M : Matrix (Fin 2) ι (Rg D)) (c : ι) :
    (v ᵥ* M) c = v 0 * M 0 c + v 1 * M 1 c := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem svF_fin (s : Rg D) (a : Fin 2) : svF D s a = sec s a := by
  fin_cases a <;> rfl

theorem svF_zero (s : Rg D) : svF D s 0 = s := rfl
theorem svF_one (s : Rg D) : svF D s 1 = 1 := rfl
theorem oneF_apply (i : ℕ) : oneF D i = 1 := rfl

theorem swF_zero (s : Rg D) (e : ℕ) : swF D s e 0 = sigmaE D.N D.K (2 ^ D.b) e s := rfl
theorem swF_one (s : Rg D) (e : ℕ) : swF D s e 1 = 1 := rfl
theorem X_eq : (setting D).E.X = monoX D.N := rfl

theorem swF_fin (s : Rg D) (e : ℕ) (a : Fin 2) :
    swF D s e a = sec (sigmaE D.N D.K (2 ^ D.b) e s) a := by
  fin_cases a <;> rfl

theorem scaleGF_col (u x : ℕ → Rg D) (c : Col D.K) :
    scaleGF D u x (Arch.colIdx c) = u 0 * x c.1 * gad D.N D.K c.2 := by
  have h2 := colIdx_lt' D c
  unfold scaleGF
  rw [Nat.div_eq_of_lt h2, Nat.mod_eq_of_lt h2, colIdx_div', colIdx_mod']

theorem mod_K (m y : ℕ) : (m * (2 * D.K) + y) % D.K = y % D.K := by
  rw [show m * (2 * D.K) + y = y + (m * 2) * D.K by ring, Nat.add_mul_mod_self_right]

theorem scaleGF_cd (X u : ℕ → Rg D) (j ri c : Col D.K) :
    scaleGF D (ginvF D X) u (Arch.cdIdx j ri c) =
      binaryDigit (X (ri.1 * C2 D + Arch.colIdx j)) ri.2 * u c.1 * gad D.N D.K c.2 := by
  have hc := colIdx_lt' D c
  have hri := colIdx_lt' D ri
  unfold scaleGF ginvF
  rw [cdIdx_eq, (div_mod_of hc).1, (div_mod_of hc).2, (div_mod_of hri).1, (div_mod_of hri).2,
    mod_K, mod_K, colIdx_div', colIdx_mod', colIdx_div', colIdx_mod']

/-! ### The coins as samples -/

section Blocks

variable (D) {κ : ℕ}

/-- The public key as a buffer. -/
def mpOf (mpk : MPKt D κ) : ℕ → Rg D := fun i => (mpkList mpk).getD i 0

/-- The attribute bytes as a buffer. -/
def xvOf (x : Growing.Attribute κ) : ℕ → ℕ := fun t => if h : t < κ then (x ⟨t, h⟩).val else 0

variable {D} (r : EncCoins (setting D) (Wb D) (Jh D) (Pos κ))

def eL1 : List (Rg D) := (bcols D).map r.eb
def eL2 : List (Rg D) := (jhs D).flatMap fun k => rowL (r.eh k)
def eL3 : List (Rg D) := (fins D.b).flatMap fun t => cdL fun d c => r.eaut t d c
def eL4 : List (Rg D) := (fins κ).flatMap fun t => rowL (r.ein t)
def eL5 : List (Rg D) := (fins κ).flatMap fun t => cdL (r.edin t)
def eL6 : List (Rg D) := rowL r.e0

/-- Positions over the layout. -/
macro "posr" : tactic => `(tactic| ((simp only [Arch.oH, Arch.oa, Arch.oA0, Arch.oAin, Arch.oAaut,
  Arch.od, Arch.ch, Arch.cca, Arch.ccb, Arch.cci, Arch.cc0, Arch.ccm, nBC, nC2, nM4, nAD, nCD, nJ2,
  Arch.jIdx, oH, oa, oA0, oAin, oAaut, od, ch, cca, ccb, cci, cc0, ccm, BC, C2, M4, AD, CD, J2,
  Arch.adIdx, Arch.cdIdx, Fin.val_zero, Fin.val_one]) <;> ring))

variable (mpk : MPKt D κ) (w : ℕ) (xa : Pos κ → ℕ) (m : Rg D)

theorem je_expOf (j : Jh D) : expOf (2 ^ D.b) (2 ^ (j.1 : ℕ)) j.2 = (helperMap D).je j := by
  obtain ⟨t, n⟩ := j
  fin_cases n <;> simp [expOf, helperMap, je]

theorem hV_eq (j : Jh D) (col : Col D.K) :
    hV D (mpOf D mpk) r.s (eL2 r) j.1 j.2 (Arch.colIdx col) = helpers (helperMap D) mpk r j col := by
  unfold hV helpers
  change _ = (sec r.s ᵥ* mpk.H j) col - (sec _ ᵥ* (setting D).G) col + r.eh j col
  rw [vecMul_G_apply (S := setting D) _ col, vecMul_two (ι := Col (setting D).τ) _ _ col,
    vecMatF_two, scaleGF_col, swF_fin, je_expOf, ← sigma_idx, svF_zero, svF_one]
  have e0 : mpOf D mpk (oH D + (2 * j.1 + j.2) * M4 D + Arch.colIdx col) = mpk.H j 0 col := by
    rw [mpOf, ← getD_mpkList_H mpk j 0 col]; congr 1; posr
  have e1 : mpOf D mpk (oH D + (2 * j.1 + j.2) * M4 D + (C2 D + Arch.colIdx col)) = mpk.H j 1 col := by
    rw [mpOf, ← getD_mpkList_H mpk j 1 col]; congr 1; posr
  have e2 : (eL2 r).getD ((2 * (j.1 : ℕ) + j.2) * C2 D + Arch.colIdx col) 0 = r.eh j col := by
    rw [eL2, show (2 * (j.1 : ℕ) + j.2) * C2 D + Arch.colIdx col = Arch.jIdx j * nC2 D + Arch.colIdx col by
      posr]
    exact (getD_flatMap_jhs (fun k => length_rowL' _) 0 j (colIdx_lt' D col)).trans (getD_rowL _ col)
  rw [e0, e1, e2, oneF_apply, sec_zero, sec_one, gad_eq]
  ring

theorem b_eq (col : BCol (Wb D) D.K) :
    vecMatF D (mpOf D mpk) 2 (BC D) (svF D r.s) 0 (Arch.bIdx col) + (eL1 r).getD (Arch.bIdx col) 0 =
      (sec r.s ᵥ* mpk.B + r.eb) col := by
  change _ = (sec r.s ᵥ* mpk.B) col + r.eb col
  rw [vecMul_two (ι := BCol (Wb D) (setting D).τ) _ _ col, vecMatF_two, svF_zero, svF_one, sec_zero,
    sec_one]
  have e0 : mpOf D mpk (0 + Arch.bIdx col) = mpk.B 0 col := by
    rw [mpOf, ← getD_mpkList_B mpk 0 col]; congr 1; simp
  have e1 : mpOf D mpk (0 + (BC D + Arch.bIdx col)) = mpk.B 1 col := by
    rw [mpOf, ← getD_mpkList_B mpk 1 col]; congr 1; simp [nBC, BC]
  have e2 : (eL1 r).getD (Arch.bIdx col) 0 = r.eb col := getD_map_bcolsOf r.eb 0 col
  rw [e0, e1, e2]

/-- `C_{g_t}` read by the second loop at the position of `(a, j)`. -/
theorem gcV_eq (t : Fin D.b) (a : Fin 2) (j : Col D.K) :
    gcV D (mpOf D mpk) t (hV D (mpOf D mpk) r.s (eL2 r) t 1) (a * C2 D + Arch.colIdx j) =
      autGC (helperMap D) mpk.H (helpers (helperMap D) mpk r) t a j := by
  have hj := colIdx_lt' D j
  unfold gcV autGC gcAut
  fin_cases a
  · simp only [Fin.zero_eta, Nat.zero_mul, Nat.zero_add, Fin.isValue]
    rw [upd_out _ _ (Or.inl hj)]
    change _ = (setting D).E.σ ((setting D).kf t) (mpk.H (t, 1) 0 j) - if (0 : Fin 2) = 1 then _ else 0
    rw [ite_eq_right (by decide), sub_zero, sigma_kf]
    congr 1
    rw [mpOf, ← getD_mpkList_H mpk (t, 1) 0 j]; congr 1; posr
  · simp only [Fin.mk_one, Nat.one_mul, Fin.isValue]
    rw [upd_in _ _ hj]
    change _ = (setting D).E.σ ((setting D).kf t) (mpk.H (t, 1) 1 j) -
      if (1 : Fin 2) = 1 then (setting D).E.σ ((setting D).kf t) (helpers (helperMap D) mpk r (t, 1) j)
      else 0
    rw [ite_eq_left rfl, sigma_kf, sigma_kf, ← hV_eq r mpk (t, 1) j]
    congr 2
    rw [mpOf, ← getD_mpkList_H mpk (t, 1) 1 j]; congr 1; posr

theorem caut_eq (t : Fin D.b) (j ri col : Col D.K) :
    s2V D κ (mpOf D mpk) r.s t (hV D (mpOf D mpk) r.s (eL2 r) t 1) (Arch.cdIdx j ri col) +
      (eL3 r).getD (t * CD D + Arch.cdIdx j ri col) 0 =
      (encrypt (helperMap D) w (half D) mpk xa m r).caut t (ri.1, j, ri.2) col := by
  change _ = (sec ((setting D).E.σ ((setting D).kf t) r.s) ᵥ* mpk.Aaut t (ri.1, j, ri.2)) col -
    ((digits (setting D) (autGC (helperMap D) mpk.H (helpers (helperMap D) mpk r) t) (ri.1, j, ri.2) •
      sec ((setting D).E.σ ((setting D).kf t) r.s)) ᵥ* (setting D).G) col + r.eaut t (ri.1, j, ri.2) col
  rw [vecMul_G_apply (S := setting D) _ col, vecMul_two (ι := Col (setting D).τ) _ _ col, Pi.smul_apply,
    smul_eq_mul, digits_eq]
  unfold s2V
  rw [vecMatF_two, scaleGF_cd, swF_zero, swF_one, swF_fin, gcV_eq, sigma_kf, sec_zero, sec_one]
  have e0 : mpOf D mpk (oAaut D κ + t * AD D + Arch.cdIdx j ri col) = mpk.Aaut t (ri.1, j, ri.2) 0 col := by
    rw [mpOf, ← getD_mpkList_Aaut mpk t 0 j ri col]; congr 1; posr
  have e1 : mpOf D mpk (oAaut D κ + t * AD D + (CD D + Arch.cdIdx j ri col)) =
      mpk.Aaut t (ri.1, j, ri.2) 1 col := by
    rw [mpOf, ← getD_mpkList_Aaut mpk t 1 j ri col]; congr 1; posr
  have e2 : (eL3 r).getD (t * CD D + Arch.cdIdx j ri col) 0 = r.eaut t (ri.1, j, ri.2) col := by
    rw [eL3, show t * CD D + Arch.cdIdx j ri col = t * nCD D + Arch.cdIdx j ri col by rw [nCD_eq']]
    exact (getD_fins_flatMap (fun t => length_cdL' _) 0 t (Arch.cdIdx_lt j ri col)).trans
      (getD_cdL _ j ri col)
  rw [e0, e1, e2, gad_eq]

theorem cinBot_eq (x : Growing.Attribute κ) (t : Fin κ) (col : Col D.K) :
    cbF D w (mpOf D mpk) (xvOf x) r.s (eL4 r) t (Arch.colIdx col) =
      cinBots w mpk (Predicate.attr x) r t col := by
  change _ = -(r.s * mpk.a t col) + (((setting D).E.X ^ (w * Predicate.attr x t) • sec r.s) ᵥ*
    (setting D).G) col + r.ein t col
  rw [vecMul_G_apply (S := setting D) _ col, Pi.smul_apply, smul_eq_mul, X_eq]
  unfold cbF cbV
  rw [vecMatF_one, scaleGF_col, svF_zero, svF_fin]
  have e0 : mpOf D mpk (oa D + t * C2 D + Arch.colIdx col) = mpk.a t col := by
    rw [mpOf, ← getD_mpkList_a mpk t col]; congr 1
  have e2 : (eL4 r).getD (t * C2 D + Arch.colIdx col) 0 = r.ein t col := by
    rw [eL4]
    exact (getD_fins_flatMap (fun t => length_rowL' _) 0 t (colIdx_lt' D col)).trans (getD_rowL _ col)
  have ex : xvOf x t = Predicate.attr x t := by simp [xvOf, Predicate.attr]
  rw [e0, e2, ex, gad_eq]
  ring

/-- `C^in_t` read by the third loop at the position of `(a, j)`. -/
theorem cmV_eq (x : Growing.Attribute κ) (t : Fin κ) (a : Fin 2) (j : Col D.K) :
    cmV D (mpOf D mpk) t (cbF D w (mpOf D mpk) (xvOf x) r.s (eL4 r) t) (a * C2 D + Arch.colIdx j) =
      cinMat (mpk.a t) (cinBots w mpk (Predicate.attr x) r t) a j := by
  have hj := colIdx_lt' D j
  unfold cmV
  fin_cases a
  · simp only [Fin.zero_eta, Nat.zero_mul, Nat.zero_add, Fin.isValue]
    rw [ite_eq_left hj]
    change _ = mpk.a t j
    rw [mpOf, ← getD_mpkList_a mpk t j]; congr 1
  · simp only [Fin.mk_one, Nat.one_mul, Fin.isValue]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    exact cinBot_eq r mpk w x t j

theorem cin_eq (x : Growing.Attribute κ) (t : Fin κ) (j ri col : Col D.K) :
    s3V D κ (mpOf D mpk) r.s t (cbF D w (mpOf D mpk) (xvOf x) r.s (eL4 r) t) (Arch.cdIdx j ri col) +
      (eL5 r).getD (t * CD D + Arch.cdIdx j ri col) 0 =
      (encrypt (helperMap D) w (half D) mpk (Predicate.attr x) m r).cin t (ri.1, j, ri.2) col := by
  change _ = (sec r.s ᵥ* mpk.Ain t (ri.1, j, ri.2)) col -
    ((digits (setting D) (cinMat (mpk.a t) (cinBots w mpk (Predicate.attr x) r t)) (ri.1, j, ri.2) •
      sec r.s) ᵥ* (setting D).G) col + r.edin t (ri.1, j, ri.2) col
  rw [vecMul_G_apply (S := setting D) _ col, vecMul_two (ι := Col (setting D).τ) _ _ col, Pi.smul_apply,
    smul_eq_mul, digits_eq]
  unfold s3V
  rw [vecMatF_two, scaleGF_cd, svF_zero, svF_one, svF_fin, cmV_eq, sec_zero, sec_one]
  have e0 : mpOf D mpk (oAin D κ + t * AD D + Arch.cdIdx j ri col) = mpk.Ain t (ri.1, j, ri.2) 0 col := by
    rw [mpOf, ← getD_mpkList_Ain mpk t 0 j ri col]; congr 1; posr
  have e1 : mpOf D mpk (oAin D κ + t * AD D + (CD D + Arch.cdIdx j ri col)) =
      mpk.Ain t (ri.1, j, ri.2) 1 col := by
    rw [mpOf, ← getD_mpkList_Ain mpk t 1 j ri col]; congr 1; posr
  have e2 : (eL5 r).getD (t * CD D + Arch.cdIdx j ri col) 0 = r.edin t (ri.1, j, ri.2) col := by
    rw [eL5, show t * CD D + Arch.cdIdx j ri col = t * nCD D + Arch.cdIdx j ri col by rw [nCD_eq']]
    exact (getD_fins_flatMap (fun t => length_cdL' _) 0 t (Arch.cdIdx_lt j ri col)).trans
      (getD_cdL _ j ri col)
  rw [e0, e1, e2, gad_eq]

theorem c0_eq (col : Col D.K) :
    c0V D κ (mpOf D mpk) r.s (Arch.colIdx col) + (eL6 r).getD (Arch.colIdx col) 0 =
      (encrypt (helperMap D) w (half D) mpk xa m r).c0 col := by
  change _ = (sec r.s ᵥ* mpk.A0) col - (sec r.s ᵥ* (setting D).G) col + r.e0 col
  rw [vecMul_G_apply (S := setting D) _ col, vecMul_two (ι := Col (setting D).τ) _ _ col]
  unfold c0V
  rw [vecMatF_two, scaleGF_col, svF_zero, svF_one, svF_fin, sec_zero, sec_one, oneF_apply]
  have e0 : mpOf D mpk (oA0 D κ + Arch.colIdx col) = mpk.A0 0 col := by
    rw [mpOf, ← getD_mpkList_A0 mpk 0 col]; congr 1; posr
  have e1 : mpOf D mpk (oA0 D κ + (C2 D + Arch.colIdx col)) = mpk.A0 1 col := by
    rw [mpOf, ← getD_mpkList_A0 mpk 1 col]; congr 1; posr
  have e2 : (eL6 r).getD (Arch.colIdx col) 0 = r.e0 col := getD_rowL _ col
  rw [e0, e1, e2, gad_eq]
  ring

theorem cm_eq (μ : Bool) :
    (vecMatF D (mpOf D mpk) 2 1 (svF D r.s) (od D κ) 0 + r.em) + accV D μ =
      (encrypt (helperMap D) w (half D) mpk xa (msgR D μ) r).cm := by
  change _ = sec r.s ⬝ᵥ mpk.d + r.em + half D * msgR D μ
  rw [vecMatF_two, svF_zero, svF_one]
  have e0 : mpOf D mpk (od D κ + 0) = mpk.d 0 := by
    rw [mpOf, ← getD_mpkList_d0 mpk]; congr 1; posr
  have e1 : mpOf D mpk (od D κ + (1 + 0)) = mpk.d 1 := by
    rw [mpOf, ← getD_mpkList_d1 mpk]; congr 1; posr
  rw [e0, e1]
  have ea : accV D μ = half D * msgR D μ := by cases μ <;> simp [accV, half, msgR]
  rw [ea]
  simp [dotProduct, Fin.sum_univ_two]

end Blocks

/-! ### Every position of the buffer is a position of the ciphertext -/

section Surj

variable (D)

theorem exists_blk {q T n : ℕ} (hq : q < T * n) : ∃ t < T, ∃ c < n, q = t * n + c := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hq
  refine ⟨q / n, ?_, q % n, Nat.mod_lt _ hn, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hn]; exact hq
  · rw [Nat.mul_comm]; exact (Nat.div_add_mod q n).symm

theorem exists_colIdx {c : ℕ} (hc : c < 2 * D.K) : ∃ col : Col D.K, Arch.colIdx col = c := by
  obtain ⟨a, ha, i, hi, rfl⟩ := exists_blk (T := 2) (n := D.K) hc
  exact ⟨(⟨a, ha⟩, ⟨i, hi⟩), rfl⟩

theorem exists_bIdx {c : ℕ} (hc : c < BC D) : ∃ col : BCol (Wb D) D.K, Arch.bIdx col = c := by
  by_cases h : c < D.mb
  · exact ⟨.inl ⟨c, h⟩, rfl⟩
  · refine ⟨.inr ⟨c - D.mb, by simp only [BC] at hc; omega⟩, ?_⟩
    show D.mb + (c - D.mb) = c
    omega

theorem exists_cdIdx {q : ℕ} (hq : q < CD D) : ∃ j ri col : Col D.K, Arch.cdIdx j ri col = q := by
  rw [CD_eq] at hq
  obtain ⟨p, hp, c, hc, rfl⟩ := exists_blk hq
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_blk hp
  obtain ⟨j, rfl⟩ := exists_colIdx D ha
  obtain ⟨ri, rfl⟩ := exists_colIdx D hb
  obtain ⟨col, rfl⟩ := exists_colIdx D hc
  exact ⟨j, ri, col, by rw [cdIdx_eq]⟩

end Surj

/-! ### The whole buffer -/

section Whole

variable {κ : ℕ} (w : ℕ) (mpk : MPKt D κ) (x : Growing.Attribute κ) (μ : Bool)
  (r : EncCoins (setting D) (Wb D) (Jh D) (Pos κ))

theorem ctFinal_getD {i : ℕ} (hi : i < Cc D κ) :
    ctFinal D κ w (mpOf D mpk) (xvOf x) μ r.s (eL1 r) (eL2 r) (eL3 r) (eL4 r) (eL5 r) (eL6 r) r.em i =
      (ctList (encrypt (helperMap D) w (half D) mpk (Predicate.attr x) (msgR D μ) r)).getD i 0 := by
  set ct := encrypt (helperMap D) w (half D) mpk (Predicate.attr x) (msgR D μ) r
  by_cases h1 : i < ch D
  · obtain ⟨col, rfl⟩ := exists_bIdx D h1
    rw [final_b _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1, b_eq r mpk col, getD_ctList_b]
    rfl
  by_cases h2 : i < cca D
  · obtain ⟨k, hk, c, hc, hq⟩ := exists_blk (show i - ch D < J2 D * C2 D by lay)
    obtain ⟨t, ht, n, hn, rfl⟩ := exists_blk (show k < D.b * 2 by simp only [J2] at hk; lay)
    obtain ⟨col, rfl⟩ := exists_colIdx D hc
    have hi' : i = ch D + (2 * t + n) * C2 D + Arch.colIdx col := by
      have : (t * 2 + n) * C2 D = (2 * t + n) * C2 D := by ring
      lay
    subst hi'
    rw [final_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hn hc]
    have := hV_eq r mpk (⟨t, ht⟩, ⟨n, hn⟩) col
    refine this.trans ?_
    rw [show ch D + (2 * t + n) * C2 D + Arch.colIdx col =
      Arch.ch D + Arch.jIdx ((⟨t, ht⟩, ⟨n, hn⟩) : Jh D) * nC2 D + Arch.colIdx col by posr]
    exact (getD_ctList_h ct _ col).symm
  by_cases h3 : i < ccb D
  · obtain ⟨t, ht, q, hq, hi'⟩ := exists_blk (show i - cca D < D.b * CD D by lay)
    obtain ⟨j, ri, col, rfl⟩ := exists_cdIdx D hq
    rw [show i = cca D + t * CD D + Arch.cdIdx j ri col by lay,
      final_aut _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hq]
    refine (caut_eq r mpk w (Predicate.attr x) (msgR D μ) ⟨t, ht⟩ j ri col).trans ?_
    rw [show cca D + t * CD D + Arch.cdIdx j ri col =
      Arch.cca D + ((⟨t, ht⟩ : Fin D.b) : ℕ) * nCD D + Arch.cdIdx j ri col by posr]
    exact (getD_ctList_caut ct _ j ri col).symm
  by_cases h4 : i < cci D κ
  · obtain ⟨t, ht, c, hc, hi'⟩ := exists_blk (show i - ccb D < κ * C2 D by lay)
    obtain ⟨col, rfl⟩ := exists_colIdx D hc
    rw [show i = ccb D + t * C2 D + Arch.colIdx col by lay,
      final_cinBot _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hc]
    refine (cinBot_eq r mpk w x ⟨t, ht⟩ col).trans ?_
    rw [show ccb D + t * C2 D + Arch.colIdx col =
      Arch.ccb D + ((⟨t, ht⟩ : Fin κ) : ℕ) * nC2 D + Arch.colIdx col by posr]
    exact (getD_ctList_cinBot ct _ col).symm
  by_cases h5 : i < cc0 D κ
  · obtain ⟨t, ht, q, hq, hi'⟩ := exists_blk (show i - cci D κ < κ * CD D by lay)
    obtain ⟨j, ri, col, rfl⟩ := exists_cdIdx D hq
    rw [show i = cci D κ + t * CD D + Arch.cdIdx j ri col by lay,
      final_cin _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hq]
    refine (cin_eq r mpk w (msgR D μ) x ⟨t, ht⟩ j ri col).trans ?_
    rw [show cci D κ + t * CD D + Arch.cdIdx j ri col =
      Arch.cci D κ + ((⟨t, ht⟩ : Fin κ) : ℕ) * nCD D + Arch.cdIdx j ri col by posr]
    exact (getD_ctList_cin ct _ j ri col).symm
  by_cases h6 : i < ccm D κ
  · obtain ⟨col, hcol⟩ := exists_colIdx D (show i - cc0 D κ < C2 D by lay)
    rw [show i = cc0 D κ + Arch.colIdx col by lay, final_c0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (colIdx_lt' D col)]
    refine (c0_eq r mpk w (Predicate.attr x) (msgR D μ) col).trans ?_
    rw [show cc0 D κ + Arch.colIdx col = Arch.cc0 D κ + Arch.colIdx col by posr]
    exact (getD_ctList_c0 ct col).symm
  · rw [show i = ccm D κ by lay, final_cm, cm_eq r mpk w (Predicate.attr x) μ,
      show ccm D κ = Arch.ccm D κ by posr]
    exact (getD_ctList_cm ct).symm

theorem length_Cc : nCT D κ = Cc D κ := by
  simp only [nCT, Cc, ccm, cc0, cci, ccb, cca, ch, BC, J2, C2, CD]; ring

/-- **The ciphertext buffer at the end of `enc` lists the ciphertext of the scheme.** -/
theorem ctFinal_ctList :
    (List.range (Cc D κ)).map
        (ctFinal D κ w (mpOf D mpk) (xvOf x) μ r.s (eL1 r) (eL2 r) (eL3 r) (eL4 r) (eL5 r) (eL6 r) r.em) =
      ctList (encrypt (helperMap D) w (half D) mpk (Predicate.attr x) (msgR D μ) r) := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, length_ctList, length_Cc]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
    exact ctFinal_getD w mpk x μ r (by simpa using h1)

end Whole

end

end AdvancedCryptography.ExpLUT.Arch.EncRun
