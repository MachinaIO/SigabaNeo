import SigabaNeoStd.Circuit.RingOps.Impl.LutTimeP
import SigabaNeoStd.Circuit.RingOps.Impl.LutArith
import SigabaNeoStd.Circuit.RingOps.Component

/-!
# The time of the program of `LutCoefs` on the canonical inputs

For `N, K ≥ 1` the time is within constant factors of
`F = (W E)² + W³ N² K (clog2 N + K + 3)`, `W = 2^b`.
-/

namespace SigabaNeo.Circuit.RingOps.LutTM

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic SigabaNeo.ComponentMachines.RingArithmetic.MatLoops

/-- The order of the cost. -/
def Fv (N K b E : ℕ) : ℕ :=
  2 ^ b * E * (2 ^ b * E) + 2 ^ b * (2 ^ b * 2 ^ b) * (N * N * K) * (Nat.clog 2 N + K + 3)

theorem clog_le_size (N : ℕ) : Nat.clog 2 N ≤ Nat.size N := by
  have h : N ≤ 2 ^ Nat.size N := (Nat.lt_size_self N).le
  exact Nat.clog_le_of_le_pow h

theorem size_le_clog (N : ℕ) : Nat.size N ≤ Nat.clog 2 N + 1 :=
  Nat.size_le.mpr (lt_of_le_of_lt (Nat.le_pow_clog (by norm_num) N)
    (Nat.pow_lt_pow_right (by norm_num) (by omega)))

theorem C0_le (N K b E : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) :
    C0 N K b E ≤ 3000 * Sm (2 ^ b) N K E (Nat.size N) := by
  have h1 := cLp_le' 0 b 5
  have h2 := cLp_le' 0 b 3
  have hb : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
  have s1 := size_le_self N; have s2 := size_le_self K; have s3 := size_le_self b
  have s4 := size_le_self E
  have hNK : N ≤ N * K := Nat.le_mul_of_pos_right _ hK
  have hW : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hNKW : N * K ≤ 2 ^ b * (N * K) := Nat.le_mul_of_pos_left _ hW
  have hKW : K ≤ 2 ^ b * K := Nat.le_mul_of_pos_left _ hW
  unfold C0 Sm
  generalize 2 ^ b = W at *
  generalize cLp 0 b 5 = A at *
  generalize cLp 0 b 3 = B at *
  ring_nf at h1 h2 hNKW hKW ⊢
  omega

theorem Bt_le (N K b E : ℕ) (hK : 1 ≤ K) : Bt N K b E ≤ 10 * Sm (2 ^ b) N K E (Nat.size N) := by
  have hb : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
  have s1 := size_le_self N; have s2 := size_le_self K; have s3 := size_le_self b
  have s4 := size_le_self E
  have hW : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  unfold Bt Sm
  generalize 2 ^ b = W at *
  nlinarith [Nat.zero_le (W * (N * K)), Nat.zero_le (W * E), Nat.zero_le (W * K),
    Nat.zero_le (W * Nat.size N)]

theorem Bm_le (N K b E : ℕ) (hK : 1 ≤ K) :
    Bm N K b E + 1 ≤ 5 * Sm' (2 ^ b) N K (Nat.size N) + Nat.size E := by
  have hb : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
  have s1 := size_le_self N; have s2 := size_le_self K; have s3 := size_le_self b
  have hW : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  unfold Bm Sm'
  generalize 2 ^ b = W at *
  nlinarith [Nat.zero_le (W * (N * K)), Nat.zero_le (W * K), Nat.zero_le (W * Nat.size N),
    Nat.mul_le_mul_left W hK]

/-- The canonical store satisfies the hypotheses of the timing lemmas. -/
theorem canon_facts (N K b E : ℕ) :
    let s := canon LutCoefs 68 [N, K, b, E]
    s pN = Component.bitsBE (Nat.size N) N ∧ s pK = Component.bitsBE (Nat.size K) K ∧
    s pb = Component.bitsBE (Nat.size b) b ∧ s pE = Component.bitsBE (Nat.size E) E ∧
    s tL = (List.replicate (2 ^ b) 0).flatMap (Component.bitsBE E) ∧
    s tMd = Component.bitsBE 1 0 ∧ ∀ i : Fin 68, 6 ≤ i.val → s i = [] := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [canon, Component.inputStore, Component.words, Component.zeroInputs, LutCoefs, pt, Size.eval, Component.env,
      List.lookup]
  · simp [canon, Component.inputStore, Component.words, Component.zeroInputs, LutCoefs, pt, Size.eval, Component.env,
      List.lookup]
  · intro i hi
    simp only [canon, Component.inputStore]
    rw [List.getD_eq_default]
    simp [Component.words, Component.zeroInputs, LutCoefs, pt]
    omega

set_option maxHeartbeats 1000000 in
theorem prog_bounds (N K b E : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) :
    exactTime prog (canon LutCoefs 68 [N, K, b, E]) + 2 ≤ 1000000000 * (Fv N K b E + 1) ∧
      Fv N K b E ≤ exactTime prog (canon LutCoefs 68 [N, K, b, E]) := by
  obtain ⟨h0, h1, h2, h3, hL, hMd, hz⟩ := canon_facts N K b E
  obtain ⟨hlo, hup⟩ := time_bounds (canon LutCoefs 68 [N, K, b, E]) h0 h1 h2 h3 hL
    (List.length_replicate) hMd hz hN hK
  generalize exactTime prog (canon LutCoefs 68 [N, K, b, E]) = T at *
  have hW : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hsN := size_le_self N
  have hcl := clog_le_size N
  have hcl' := size_le_clog N
  have hD : 2 ^ b * (2 * N / 2 ^ b) ≤ 2 * N := by
    rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hG : Gc (2 ^ b) N K E (Nat.size N) ≤ Fv N K b E := by
    unfold Gc Fv
    have : Nat.size N + 2 + K ≤ Nat.clog 2 N + K + 3 := by omega
    have := Nat.mul_le_mul_left (2 ^ b * (2 ^ b * 2 ^ b) * (N * N * K)) this
    omega
  constructor
  · -- upper bound
    have hS := Sm_sq (E := E) hW hN hK hsN
    have hSP := SmP_le (E := E) hW hN hK hsN
    have hEP := sEP_le (E := E) (sE := Nat.size E) hW hN hK hsN rfl
    have hC0 := C0_le N K b E hN hK
    have hBt := Bt_le N K b E hK
    have hBm := Bm_le N K b E hK
    have hRt := Rtab_le (Bt N K b E) (2 ^ b) E (K - b) (Nat.size N + 2) (K + 1)
    have hRm := Rmain_le (Bm N K b E) (2 ^ b) N (Nat.size N + 2) (K + 1) K (2 * N / 2 ^ b)
    have hE := size_le_self E; have hKs := size_le_self K; have hbs := size_le_self b
    have hb : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
    set W := 2 ^ b with hWdef
    set S := Sm W N K E (Nat.size N) with hSdef
    set S' := Sm' W N K (Nat.size N) with hS'def
    set P := Pm' W N K (Nat.size N) with hPdef
    set G := Gc W N K E (Nat.size N) with hGdef
    have hS1 : 1 ≤ S := by rw [hSdef]; unfold Sm; omega
    have hS'S : S' ≤ S := by rw [hSdef, hS'def]; unfold Sm Sm'; omega
    have hES : E ≤ S := by rw [hSdef]; unfold Sm; omega
    have hWE : W * E + Nat.size N + Nat.size K + Nat.size b + Nat.size E + 1 ≤ 3 * S := by
      rw [hSdef]; unfold Sm
      have : Nat.size N ≤ N := hsN
      nlinarith [Nat.le_mul_of_pos_left K hW]
    -- the table factor
    have hTf : W * (E + (K - b) + (Nat.size N + 2) + (K + 1) + 1) + 1 ≤ 2 * S := by
      rw [hSdef]; unfold Sm
      have : W * (E + (K - b) + (Nat.size N + 2) + (K + 1) + 1) ≤
          W * E + W * K + W * (Nat.size N + 2) + W * K + 2 * W := by
        calc W * (E + (K - b) + (Nat.size N + 2) + (K + 1) + 1) ≤
            W * (E + K + (Nat.size N + 2) + K + 2) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring
      omega
    -- the main loop factor
    have hMf : W * (N * (W * (Nat.size N + 2 + (K + 1) + 1) + K + 1) + 2 * N / W + 1) + 1 ≤
        7 * P := by
      rw [hPdef]; unfold Pm'
      have e : W * (N * (W * (Nat.size N + 2 + (K + 1) + 1) + K + 1) + 2 * N / W + 1) + 1 =
          W * W * N * (Nat.size N + K + 4) + W * N * K + W * N + W * (2 * N / W) + W + 1 := by
        ring
      rw [e]
      have p0 : 1 ≤ W * W * N * (Nat.size N + K + 4) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hW hW) hN) (by omega)
      have p1 : W * N * K ≤ W * W * N * (Nat.size N + K + 4) := by
        calc W * N * K = 1 * (W * N) * K := by ring
          _ ≤ W * (W * N) * (Nat.size N + K + 4) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hW)
              (by omega)
          _ = _ := by ring
      have p2 : W * N ≤ W * W * N * (Nat.size N + K + 4) := by
        calc W * N = W * N * 1 * 1 := by ring
          _ ≤ W * N * W * (Nat.size N + K + 4) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hW)
              (by omega)
          _ = _ := by ring
      have p3 : N ≤ W * N := Nat.le_mul_of_pos_left _ hW
      have p4 : W ≤ W * N := Nat.le_mul_of_pos_right _ hN
      omega
    have hRt' : Rtab (Bt N K b E) W E (K - b) (Nat.size N + 2) (K + 1) ≤ 110 * (11 * S) * (2 * S) :=
      hRt.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hTf)
    have hRm' : Rmain (Bm N K b E) W N (Nat.size N + 2) (K + 1) K (2 * N / W) ≤
        500 * (5 * S' + Nat.size E) * (7 * P) :=
      hRm.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hBm) hMf)
    have hset : (W * E + Nat.size N + Nat.size K + Nat.size b + Nat.size E + 1 + C0 N K b E + 1) *
        C0 N K b E ≤ (3005 * S) * (3000 * S) :=
      Nat.mul_le_mul (by omega) hC0
    have hSS : S ≤ S * S := Nat.le_mul_self S
    have e1 : 3005 * S * (3000 * S) = 9015000 * (S * S) := by ring
    have e2 : 110 * (11 * S) * (2 * S) = 2420 * (S * S) := by ring
    have e3 : 500 * (5 * S' + Nat.size E) * (7 * P) = 17500 * (S' * P) + 3500 * (Nat.size E * P) := by
      ring
    rw [e1] at hset; rw [e2] at hRt'; rw [e3] at hRm'
    omega
  · -- lower bound
    have hT := (Rtab_ge (2 ^ b * E) (2 ^ b) E (K - b) (Nat.size N + 2) (K + 1)).trans
      (le_trans (Nat.le_add_right _ _) hlo)
    have hM := (Rmain_ge (2 ^ b * (N * K)) (2 ^ b) N (Nat.size N + 2) (K + 1) K
      (2 * N / 2 ^ b)).trans (le_trans (Nat.le_add_left _ _) hlo)
    have hboth := Nat.add_le_add (Rtab_ge (2 ^ b * E) (2 ^ b) E (K - b) (Nat.size N + 2) (K + 1))
      (Rmain_ge (2 ^ b * (N * K)) (2 ^ b) N (Nat.size N + 2) (K + 1) K (2 * N / 2 ^ b))
    have hc : Nat.clog 2 N + K + 3 ≤ Nat.size N + 2 + (K + 1) := by omega
    have := Nat.mul_le_mul_left (2 ^ b * (2 ^ b * 2 ^ b) * (N * N * K)) hc
    have e1 : 2 ^ b * (E * (2 ^ b * E)) = 2 ^ b * E * (2 ^ b * E) := by ring
    have e2 : 2 ^ b * (N * (2 ^ b * ((Nat.size N + 2 + (K + 1)) * (2 ^ b * (N * K))))) =
        2 ^ b * (2 ^ b * 2 ^ b) * (N * N * K) * (Nat.size N + 2 + (K + 1)) := by ring
    unfold Fv
    omega

end SigabaNeo.Circuit.RingOps.LutTM
