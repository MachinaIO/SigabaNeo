import PE.ExpLUT.Impl.TableTight

/-!
# The two-sided bound of the `TableParse` machine, from the bounds of the prelude and of `degS0`
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords SigabaNeo.ComponentMachines.ExpLUTTable
open scoped Prog

namespace TableTM

/-- The canonical store. -/
abbrev s0 (S b T M Wl : ℕ) : Tape.Store 48 := ofList (I0 S b T M Wl (List.replicate M false) 0)

theorem time_S0 {b T M Wl : ℕ} (hT : 0 < T) {Ku Kl Km : ℕ}
    (hu : exactTime degS0 (s0 0 b T M Wl) ≤ Ku * (Rm 0 b T * Bm 0 b T M Wl))
    (hl : Rm 0 b T * Bm 0 b T M Wl ≤ Kl * exactTime degS0 (s0 0 b T M Wl))
    (hm : maxLen (run degS0 (s0 0 b T M Wl)) ≤ Km * Bm 0 b T M Wl) :
    exactTime prog (canon TableParse 48 [0, b, T, M, Wl]) ≤
        (Ku + 200 * Km + 500) * (Rm 0 b T * Bm 0 b T M Wl) ∧
      Rm 0 b T * Bm 0 b T M Wl ≤ Kl * exactTime prog (canon TableParse 48 [0, b, T, M, Wl]) := by
  rw [canon_eq]
  have h2 : (s0 0 b T M Wl) 2 ≠ [] := by simpa [I0] using bitsBE_size_ne_nil hT
  have h0 : (s0 0 b T M Wl) 0 = [] := by simp [I0, Component.bitsBE]
  have eb : exactTime body (s0 0 b T M Wl) = 1 + (1 + exactTime degS0 (s0 0 b T M Wl)) := by
    rw [body, exactTime_ifBlank, if_neg h2, exactTime_ifBlank, if_pos h0]
  have er : run body (s0 0 b T M Wl) = run degS0 (s0 0 b T M Wl) := by
    rw [body, run_ifBlank, if_neg h2, run_ifBlank, if_pos h0]
  have hb := bm_pos (S := 0) (b := b) (T := T) (M := M) (Wl := Wl)
  have hR : 1 ≤ Rm 0 b T := by
    unfold Rm; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hRB : Bm 0 b T M Wl ≤ Rm 0 b T * Bm 0 b T M Wl := Nat.le_mul_of_pos_left _ hR
  have ho := time_outp (run body (s0 0 b T M Wl)) (Km * Bm 0 b T M Wl + 1) (by omega)
    (by rw [er]; omega)
  change exactTime body (s0 0 b T M Wl) + exactTime outp (run body (s0 0 b T M Wl)) ≤ _ ∧
    _ ≤ Kl * (exactTime body (s0 0 b T M Wl) + exactTime outp (run body (s0 0 b T M Wl)))
  rw [eb]
  have hK : Km * Bm 0 b T M Wl ≤ Km * (Rm 0 b T * Bm 0 b T M Wl) := Nat.mul_le_mul_left _ hRB
  generalize Rm 0 b T * Bm 0 b T M Wl = X at *
  have e : (Ku + 200 * Km + 500) * X = Ku * X + 200 * (Km * X) + 500 * X := by ring
  rw [e]
  have : 1 ≤ X := le_trans hb hRB
  constructor
  · omega
  · nlinarith

theorem tight_of {Kp Ku Kl Km : ℕ}
    (hpre : ∀ S b T M Wl, 0 < S → 0 < T →
      exactTime pre (s0 S b T M Wl) ≤ Kp * (Rm S b T * Bm S b T M Wl))
    (hu : ∀ b T M Wl, 0 < T → exactTime degS0 (s0 0 b T M Wl) ≤ Ku * (Rm 0 b T * Bm 0 b T M Wl))
    (hl : ∀ b T M Wl, 0 < T → Rm 0 b T * Bm 0 b T M Wl ≤ Kl * exactTime degS0 (s0 0 b T M Wl))
    (hm : ∀ b T M Wl, 0 < T → maxLen (run degS0 (s0 0 b T M Wl)) ≤ Km * Bm 0 b T M Wl) :
    ∃ C, 0 < C ∧ ∀ ps, ps.length = TableParse.params.length →
      exactTime prog (canon TableParse 48 ps) ≤ C * (cost.eval 0 (TableParse.env ps) + 1) ∧
        cost.eval 0 (TableParse.env ps) ≤ C * exactTime prog (canon TableParse 48 ps) := by
  refine ⟨3 * (Kp + Ku + 200 * Km + Kl + 3000), by omega, fun ps hps => ?_⟩
  set K := Kp + Ku + 200 * Km + Kl + 3000 with hK
  match ps, hps with
  | [S, b, T, M, Wl], _ =>
    rw [cost_eval]
    have g := time_ge_inputs S b T M Wl
    have c1 := clog_le_size S; have c2 := clog_le_size b
    have c3 := size_le_clog S; have c4 := size_le_clog b
    have z1 := bmC_le S b T M Wl
    have z2 := bm_le S b T M Wl
    generalize hE : exactTime prog (canon TableParse 48 [S, b, T, M, Wl]) = E at *
    generalize hsm : M + Wl + Nat.clog 2 S + Nat.clog 2 b + 1 = sm
    rcases Nat.eq_zero_or_pos T with hT | hT
    · subst hT
      have h := time_T0 S b M Wl
      rw [hE] at h
      have hr : Rm S b 0 = 0 := by simp [Rm]
      rw [hr, Nat.zero_mul, Nat.zero_add]
      constructor
      · calc E ≤ 1500 * (sm + 1) := by omega
          _ ≤ 3 * K * (sm + 1) := Nat.mul_le_mul_right _ (by omega)
      · calc sm ≤ 3 * E := by omega
          _ ≤ 3 * K * E := Nat.mul_le_mul_right _ (by omega)
    have hR : 1 ≤ Rm S b T := by
      unfold Rm; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hBC : 1 ≤ BmC S b T M Wl := by unfold BmC; exact Nat.succ_pos _
    have hsB : sm ≤ BmC S b T M Wl := by
      rw [← hsm]; simp only [BmC]
      generalize 2 ^ aw S * aw S = r; generalize T * 2 ^ b * b = u; generalize (2 : ℕ) ^ b = v
      omega
    have hYs : sm ≤ Rm S b T * BmC S b T M Wl := hsB.trans (Nat.le_mul_of_pos_left _ hR)
    have hZ : Rm S b T * Bm S b T M Wl ≤ 3 * (Rm S b T * BmC S b T M Wl + sm + 1) := by
      have h1 : Rm S b T * Bm S b T M Wl ≤ Rm S b T * (3 * BmC S b T M Wl) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_left_comm] at h1
      omega
    have hc : Rm S b T * BmC S b T M Wl ≤ Rm S b T * Bm S b T M Wl := Nat.mul_le_mul_left _ z1
    rcases Nat.eq_zero_or_pos S with hS | hS
    · subst hS
      obtain ⟨h1, h2⟩ := time_S0 hT (hu b T M Wl hT) (hl b T M Wl hT) (hm b T M Wl hT)
      rw [hE] at h1 h2
      constructor
      · calc E ≤ (Ku + 200 * Km + 500) * (Rm 0 b T * Bm 0 b T M Wl) := h1
          _ ≤ K * (3 * (Rm 0 b T * BmC 0 b T M Wl + sm + 1)) := Nat.mul_le_mul (by omega) hZ
          _ = 3 * K * (Rm 0 b T * BmC 0 b T M Wl + sm + 1) := by ring
      · calc Rm 0 b T * BmC 0 b T M Wl + sm ≤ Kl * E + 3 * E := by omega
          _ = (Kl + 3) * E := by ring
          _ ≤ 3 * K * E := Nat.mul_le_mul_right _ (by omega)
    · obtain ⟨h1, h2⟩ := time_main hS hT b M Wl (hpre S b T M Wl hS hT)
      rw [hE] at h1 h2
      constructor
      · calc E ≤ (Kp + 2000) * (Rm S b T * Bm S b T M Wl) := h1
          _ ≤ K * (3 * (Rm S b T * BmC S b T M Wl + sm + 1)) := Nat.mul_le_mul (by omega) hZ
          _ = 3 * K * (Rm S b T * BmC S b T M Wl + sm + 1) := by ring
      · calc Rm S b T * BmC S b T M Wl + sm ≤ 13 * E := by omega
          _ ≤ 3 * K * E := Nat.mul_le_mul_right _ (by omega)

end TableTM

end AdvancedCryptography.ExpLUT.Arch
