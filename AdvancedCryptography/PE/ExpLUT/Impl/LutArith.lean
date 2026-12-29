import PE.ExpLUT.Impl.LutTime

/-!
# Arithmetic bounds on the charged times of `LutCoefs`
-/

namespace AdvancedCryptography.ExpLUT.Arch.LutTM

open SigabaNeo.ComponentMachines.ExpLUTArith.MatLoops

theorem cLp_le' (M w R : ℕ) : cLp M w R ≤ 5 * (M + 1) + w * (2 * M + 4 + R) := by
  have := cLp_le M w R; omega

theorem Re_le (M E r w a : ℕ) : Re M E r w a ≤ 100 * (M + 1) * (E + r + w + a + 1) := by
  unfold Re
  have h1 := cLp_le' M E (44 * M + 71)
  have h2 := cLp_le' M r (14 * M + 22)
  have h3 := cLp_le' M w (10 * M + 17)
  have h4 := cLp_le' M a (10 * M + 17)
  nlinarith [Nat.zero_le (E * M), Nat.zero_le (r * M), Nat.zero_le (w * M), Nat.zero_le (a * M)]

theorem Rtab_le (M W E r w a : ℕ) :
    Rtab M W E r w a ≤ 110 * (M + 1) * (W * (E + r + w + a + 1) + 1) := by
  unfold Rtab
  have h1 := cLp_le' M W (Re M E r w a)
  have h2 := Re_le M E r w a
  have h3 := Nat.mul_le_mul_left W h2
  nlinarith [Nat.zero_le (W * M), Nat.zero_le (W * (E + r + w + a + 1) * M)]

theorem Ri_le (M w a : ℕ) : Ri M w a ≤ 200 * (M + 1) * (w + a + 1) := by
  unfold Ri
  have h1 := cLp_le' M w (4 * M + 8)
  have h2 := cLp_le' M a (4 * M + 8)
  nlinarith [Nat.zero_le (w * M), Nat.zero_le (a * M)]

theorem Rt_le (M W w a K : ℕ) : Rt M W w a K ≤ 300 * (M + 1) * (W * (w + a + 1) + K + 1) := by
  unfold Rt
  have h1 := cLp_le' M W (Ri M w a)
  have h2 := cLp_le' M K (10 * M + 17)
  have h3 := Nat.mul_le_mul_left W (Ri_le M w a)
  nlinarith [Nat.zero_le (W * M), Nat.zero_le (K * M), Nat.zero_le (W * (w + a + 1) * M)]

theorem Rj_le (M W N w a K d : ℕ) :
    Rj M W N w a K d ≤ 400 * (M + 1) * (N * (W * (w + a + 1) + K + 1) + d + 1) := by
  unfold Rj
  have h1 := cLp_le' M N (Rt M W w a K)
  have h2 := cLp_le' M d (12 * M + 19)
  have h3 := Nat.mul_le_mul_left N (Rt_le M W w a K)
  generalize Rt M W w a K = R at *
  generalize cLp M N R = A at *
  generalize cLp M d (12 * M + 19) = B at *
  have hX : 1 ≤ W * (w + a + 1) + K + 1 := by omega
  generalize W * (w + a + 1) + K + 1 = X at *
  nlinarith [Nat.zero_le (N * M), Nat.zero_le (d * M), Nat.zero_le (N * X * M), Nat.mul_le_mul_left (N * (M + 1)) hX]

theorem Rmain_le (M W N w a K d : ℕ) :
    Rmain M W N w a K d ≤ 500 * (M + 1) * (W * (N * (W * (w + a + 1) + K + 1) + d + 1) + 1) := by
  unfold Rmain
  have h1 := cLp_le' M W (Rj M W N w a K d)
  have h3 := Nat.mul_le_mul_left W (Rj_le M W N w a K d)
  generalize Rj M W N w a K d = R at *
  generalize cLp M W R = A at *
  have hX : 1 ≤ N * (W * (w + a + 1) + K + 1) + d + 1 := by omega
  generalize N * (W * (w + a + 1) + K + 1) + d + 1 = X at *
  nlinarith [Nat.zero_le (W * M), Nat.zero_le (W * X * M), Nat.mul_le_mul_left (W * (M + 1)) hX]

theorem Rtab_ge (M W E r w a : ℕ) : W * (E * M) ≤ Rtab M W E r w a := by
  unfold Rtab Re
  have h1 := cLp_ge M W (cLp M E (44 * M + 71) + (2 * M + 4) + (2 * M + 4) +
    cLp M r (14 * M + 22) + cLp M w (10 * M + 17) + cLp M a (10 * M + 17))
  have h2 := cLp_ge M E (44 * M + 71)
  have h3 : E * M ≤ cLp M E (44 * M + 71) := le_trans (by nlinarith) h2
  have h4 := Nat.mul_le_mul_left W h3
  nlinarith

theorem Rmain_ge (M W N w a K d : ℕ) : W * (N * (W * ((w + a) * M))) ≤ Rmain M W N w a K d := by
  have hi : (w + a) * M ≤ Ri M w a := by
    unfold Ri
    have := cLp_ge M w (4 * M + 8); have := cLp_ge M a (4 * M + 8); nlinarith
  have ht : W * Ri M w a ≤ Rt M W w a K := by
    unfold Rt
    have := cLp_ge M W (Ri M w a); nlinarith
  have hj : N * Rt M W w a K ≤ Rj M W N w a K d := by
    unfold Rj
    have := cLp_ge M N (Rt M W w a K); nlinarith
  have hm : W * Rj M W N w a K d ≤ Rmain M W N w a K d := by
    unfold Rmain
    have := cLp_ge M W (Rj M W N w a K d); nlinarith
  have := Nat.mul_le_mul_left W (Nat.mul_le_mul_left N ((Nat.mul_le_mul_left W hi).trans ht))
  have := Nat.mul_le_mul_left W (Nat.mul_le_mul_left N ((Nat.mul_le_mul_left W hi).trans ht) |>.trans hj)
  exact this.trans hm

end AdvancedCryptography.ExpLUT.Arch.LutTM

namespace AdvancedCryptography.ExpLUT.Arch.LutTM

theorem amgm (x y : ℕ) : 2 * (x * y) ≤ x * x + y * y := by
  rcases le_total x y with h | h
  · have := Nat.mul_le_mul_left (y - x) (Nat.sub_le_sub_right h x)
    zify [h] at this ⊢; nlinarith
  · have := Nat.mul_le_mul_left (x - y) (Nat.sub_le_sub_right h y)
    zify [h] at this ⊢; nlinarith

theorem sq8 (a b c d e f g h : ℕ) :
    (a + b + c + d + e + f + g + h) * (a + b + c + d + e + f + g + h) ≤
      8 * (a * a + b * b + c * c + d * d + e * e + f * f + g * g + h * h) := by
  nlinarith [amgm a b, amgm a c, amgm a d, amgm a e, amgm a f, amgm a g, amgm a h,
    amgm b c, amgm b d, amgm b e, amgm b f, amgm b g, amgm b h, amgm c d, amgm c e, amgm c f,
    amgm c g, amgm c h, amgm d e, amgm d f, amgm d g, amgm d h, amgm e f, amgm e g, amgm e h,
    amgm f g, amgm f h, amgm g h]

theorem pow4_le (s : ℕ) : s * s * s * s ≤ 4 * 4 ^ s := by
  induction s with
  | zero => simp
  | succ n ih =>
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n <;> norm_num
    · rw [pow_succ]
      have : (n + 1) * (n + 1) * (n + 1) * (n + 1) ≤ 4 * (n * n * n * n) := by
        nlinarith [Nat.mul_le_mul h h, Nat.mul_le_mul (Nat.mul_le_mul h h) h]
      omega

/-- `size E` is logarithmic: `(size E)^4 ≤ 16 E²`. -/
theorem size_pow4 (E : ℕ) : Nat.size E * Nat.size E * Nat.size E * Nat.size E ≤ 16 * (E * E) := by
  rcases Nat.eq_zero_or_pos E with h | h
  · subst h; simp
  have hs : 2 ^ Nat.size E ≤ 2 * E := by
    have hpos : 0 < Nat.size E := Nat.size_pos.mpr h
    have : 2 ^ (Nat.size E - 1) ≤ E := by
      by_contra hc
      have := Nat.size_le.mpr (not_le.mp hc)
      omega
    calc 2 ^ Nat.size E = 2 * 2 ^ (Nat.size E - 1) := by
          rw [← pow_succ']; congr 1; omega
      _ ≤ 2 * E := by omega
  have h4 : 4 ^ Nat.size E = 2 ^ Nat.size E * 2 ^ Nat.size E := by
    rw [← mul_pow]; norm_num
  have := pow4_le (Nat.size E)
  have := Nat.mul_le_mul hs hs
  nlinarith

end AdvancedCryptography.ExpLUT.Arch.LutTM

namespace AdvancedCryptography.ExpLUT.Arch.LutTM

section Upper
variable {W N K E sN sE D : ℕ}

/-- The order of the cost (with `w = size N + 2` for `clog2 N + 3`). -/
def Gc (W N K E sN : ℕ) : ℕ := W * E * (W * E) + W * (W * W) * (N * N * K) * (sN + 2 + K)

/-- The words that the setup and the tables sweep. -/
def Sm (W N K E sN : ℕ) : ℕ :=
  W * E + W * (N * K) + W * (sN + 2) + W * K + W + N + E + 1

/-- The words that the main loop sweeps, but `size E`. -/
def Sm' (W N K sN : ℕ) : ℕ := W * (N * K) + W * (sN + 2) + W * K + W + N + 1

/-- The work of the main loop, per cell of its longest word. -/
def Pm' (W N K sN : ℕ) : ℕ := W * W * N * (sN + K + 4)

variable (hW : 1 ≤ W) (hN : 1 ≤ N) (hK : 1 ≤ K) (hsN : sN ≤ N)
include hW hN hK hsN

theorem Sm_sq : Sm W N K E sN * Sm W N K E sN ≤ 72 * (Gc W N K E sN + 1) := by
  have hw : sN + 2 ≤ 3 * N := by omega
  have q2 : W * (N * K) * (W * (N * K)) ≤ W * (W * W) * (N * N * K) * (sN + 2 + K) := by
    have : K ≤ W * (sN + 2 + K) := le_trans (by omega) (Nat.le_mul_of_pos_left _ hW)
    calc _ = (W * W * (N * N * K)) * K := by ring
      _ ≤ (W * W * (N * N * K)) * (W * (sN + 2 + K)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have q3 : W * (sN + 2) * (W * (sN + 2)) ≤ 3 * (W * (W * W) * (N * N * K) * (sN + 2 + K)) := by
    have : (sN + 2) * (sN + 2) ≤ (3 * N) * (sN + 2) := Nat.mul_le_mul_right _ hw
    have h2 : 3 * N * (sN + 2) ≤ 3 * (W * (N * N * K) * (sN + 2 + K)) := by
      have : N ≤ W * (N * K) := by
        calc N = 1 * (N * 1) := by ring
          _ ≤ W * (N * K) := Nat.mul_le_mul hW (Nat.mul_le_mul_left _ hK)
      have := Nat.mul_le_mul this (show sN + 2 ≤ N * (sN + 2 + K) from
        le_trans (by omega) (Nat.le_mul_of_pos_left _ hN))
      calc 3 * N * (sN + 2) = 3 * (N * (sN + 2)) := by ring
        _ ≤ 3 * (W * (N * K) * (N * (sN + 2 + K))) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    calc _ = (W * W) * ((sN + 2) * (sN + 2)) := by ring
      _ ≤ (W * W) * (3 * (W * (N * N * K) * (sN + 2 + K))) :=
          Nat.mul_le_mul_left _ (this.trans h2)
      _ = _ := by ring
  have hbig : W * W ≤ W * (W * W) * (N * N * K) * (sN + 2 + K) := by
    have h1 : 1 ≤ W * (N * N * K) * (sN + 2 + K) :=
      Nat.mul_pos (Nat.mul_pos hW (Nat.mul_pos (Nat.mul_pos hN hN) hK)) (by omega)
    calc W * W = W * W * 1 := by ring
      _ ≤ W * W * (W * (N * N * K) * (sN + 2 + K)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have q4 : W * K * (W * K) ≤ W * (W * W) * (N * N * K) * (sN + 2 + K) := by
    have : K ≤ W * (N * N) * (sN + 2 + K) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.mul_pos hW (Nat.mul_pos hN hN)))
    calc _ = (W * W * K) * K := by ring
      _ ≤ (W * W * K) * (W * (N * N) * (sN + 2 + K)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have q5 : W * W ≤ W * (W * W) * (N * N * K) * (sN + 2 + K) := hbig
  have q6 : N * N ≤ W * (W * W) * (N * N * K) * (sN + 2 + K) := by
    have h1 : 1 ≤ W * (W * W) * K * (sN + 2 + K) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hW (Nat.mul_pos hW hW)) hK) (by omega)
    calc N * N = N * N * 1 := by ring
      _ ≤ N * N * (W * (W * W) * K * (sN + 2 + K)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have q7 : E * E ≤ W * E * (W * E) := Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hW)
    (Nat.le_mul_of_pos_left _ hW)
  have := sq8 (W * E) (W * (N * K)) (W * (sN + 2)) (W * K) W N E 1
  unfold Sm Gc
  nlinarith

theorem SmP_le : Sm' W N K sN * Pm' W N K sN ≤ 16 * Gc W N K E sN := by
  have hP : Pm' W N K sN ≤ 2 * (W * W * N * (sN + 2 + K)) := by
    unfold Pm'
    calc W * W * N * (sN + K + 4) ≤ W * W * N * (2 * (sN + 2 + K)) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  set Q := W * W * N * (sN + 2 + K) with hQ
  have hw : sN + 2 ≤ 3 * N := by omega
  have hG : W * (N * K) * Q ≤ Gc W N K E sN := by
    unfold Gc; rw [hQ]; nlinarith [Nat.zero_le (W * E * (W * E))]
  have a1 : W * (sN + 2) * Q ≤ 3 * (W * (N * K) * Q) := by
    have : W * (sN + 2) ≤ 3 * (W * (N * K)) := by
      have := Nat.mul_le_mul_left W (hw.trans (Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_right N hK)))
      nlinarith
    nlinarith [Nat.mul_le_mul_right Q this]
  have a2 : W * K * Q ≤ W * (N * K) * Q :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hN))
  have a3 : W * Q ≤ W * (N * K) * Q :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hK))
  have a4 : N * Q ≤ W * (N * K) * Q := by
    have : N ≤ W * (N * K) := by
      calc N = 1 * (N * 1) := by ring
        _ ≤ W * (N * K) := Nat.mul_le_mul hW (Nat.mul_le_mul_left _ hK)
    exact Nat.mul_le_mul_right _ this
  have a5 : Q ≤ W * (N * K) * Q := Nat.le_mul_of_pos_left _ (Nat.mul_pos hW (Nat.mul_pos hN hK))
  have : Sm' W N K sN * Q ≤ 8 * (W * (N * K) * Q) := by unfold Sm'; nlinarith
  calc Sm' W N K sN * Pm' W N K sN ≤ Sm' W N K sN * (2 * Q) := Nat.mul_le_mul_left _ hP
    _ = 2 * (Sm' W N K sN * Q) := by ring
    _ ≤ 16 * Gc W N K E sN := by omega

theorem sEP_le (hsE : sE = Nat.size E) : sE * Pm' W N K sN ≤ 200 * Gc W N K E sN := by
  have hG : W * (N * K) * Pm' W N K sN ≤ 6 * Gc W N K E sN := by
    have := SmP_le (E := E) hW hN hK hsN
    have : W * (N * K) * Pm' W N K sN ≤ Sm' W N K sN * Pm' W N K sN :=
      Nat.mul_le_mul_right _ (by unfold Sm'; omega)
    -- a sharper bound is not needed
    have hP : Pm' W N K sN ≤ 2 * (W * W * N * (sN + 2 + K)) := by
      unfold Pm'
      calc W * W * N * (sN + K + 4) ≤ W * W * N * (2 * (sN + 2 + K)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have : W * (N * K) * (W * W * N * (sN + 2 + K)) ≤ Gc W N K E sN := by
      unfold Gc; nlinarith [Nat.zero_le (W * E * (W * E))]
    nlinarith [Nat.mul_le_mul_left (W * (N * K)) hP]
  rcases Nat.lt_or_ge (W * (N * K)) sE with h | h
  swap
  · nlinarith [Nat.mul_le_mul_right (Pm' W N K sN) h]
  · have hWs : W ≤ sE := by
      have : W ≤ W * (N * K) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hK)
      omega
    have hWN : W * N ≤ sE := by
      have : W * N ≤ W * (N * K) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hK)
      omega
    have hNs : N ≤ sE := by
      have : N ≤ W * N := Nat.le_mul_of_pos_left _ hW
      omega
    have hKs : K ≤ sE := by
      have : K ≤ W * (N * K) := le_trans (Nat.le_mul_of_pos_left _ hN)
        (Nat.le_mul_of_pos_left _ hW)
      omega
    have hP : Pm' W N K sN ≤ 7 * (sE * sE * sE) := by
      unfold Pm'
      have h1 : W * W * N ≤ sE * sE := by
        calc W * W * N = W * (W * N) := by ring
          _ ≤ sE * sE := Nat.mul_le_mul hWs hWN
      have h2 : sN + K + 4 ≤ 7 * sE := by
        have : 1 ≤ sE := le_trans hW hWs
        omega
      calc W * W * N * (sN + K + 4) ≤ (sE * sE) * (7 * sE) := Nat.mul_le_mul h1 h2
        _ = _ := by ring
    have h4 := size_pow4 E
    rw [← hsE] at h4
    have hE : E * E ≤ W * E * (W * E) := Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hW)
      (Nat.le_mul_of_pos_left _ hW)
    have : sE * Pm' W N K sN ≤ 7 * (sE * sE * sE * sE) := by
      calc sE * Pm' W N K sN ≤ sE * (7 * (sE * sE * sE)) := Nat.mul_le_mul_left _ hP
        _ = _ := by ring
    unfold Gc
    nlinarith [Nat.zero_le (W * (W * W) * (N * N * K) * (sN + 2 + K))]

end Upper

end AdvancedCryptography.ExpLUT.Arch.LutTM
