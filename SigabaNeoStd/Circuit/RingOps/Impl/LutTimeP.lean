import SigabaNeoStd.Circuit.RingOps.Impl.LutTimeS
import SigabaNeoStd.Circuit.RingOps.Impl.LutCorrect

/-!
# The stores after the setup of `LutCoefs`, and their longest words
-/

namespace SigabaNeo.Circuit.RingOps.LutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic SigabaNeo.ComponentMachines.RingArithmetic.MatLoops

/-- The store after `setU`. -/
def SU (s : Tape.Store 68) (N K b E : ℕ) : Tape.Store 68 :=
  Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update s
      tUN (List.replicate N true)) tUK (List.replicate K true)) tUb (List.replicate b true))
      tUE (List.replicate E true)) tM2 (Component.bitsBE (Nat.size N + 2) (2 * N)))
      tWb (true :: List.replicate b false)) tUW (List.replicate (2 ^ b) true))
      tU2N (List.replicate (2 * N) true))
      tYd ((Component.bitsBE (Nat.size N + 2) (2 * N)).drop b))
      tDw ((Component.bitsBE (Nat.size N + 2) (2 * N)).take (Nat.size N + 2 - b)))
      tUD (List.replicate (2 * N / 2 ^ b) true)

/-- The store after `setW`. -/
def SW (X : Tape.Store 68) (N K b : ℕ) : Tape.Store 68 :=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update X tCl []) tUKb (List.replicate (K - b) true)) tTw (List.replicate (Nat.size N + 2) true)) tTa (List.replicate (K + 1) true)) tZw (Component.bitsBE (Nat.size N + 2) 0)) tONEw (Component.bitsBE (Nat.size N + 2) 1)) tNw (Component.bitsBE (Nat.size N + 2) N)) tKw (Component.bitsBE (Nat.size N + 2) 1)) tTOP (topM K)) tLOW (lowM K)) tONEK (oneM K)) tZf (false :: List.replicate N true)) tZT (List.replicate (N + 1) false)) tNK (Component.bitsBE (Nat.size N + 2) 0)) tTt (Component.bitsBE (Nat.size N + 2) 0)) tTN (List.replicate (Nat.size N + 2) false)) tO (List.replicate (Nat.size N + 2) false)) tPar (List.replicate (Nat.size N + 2) false)) tKa (List.replicate (Nat.size N + 2) false)) tNKs (List.replicate (Nat.size N + 2) false)) tEw (List.replicate (Nat.size N + 2) false)) tV (List.replicate (Nat.size N + 2) false)) tD1 (List.replicate (Nat.size N + 2) false)) tD2 (List.replicate (Nat.size N + 2) false)) tEH (Component.bitsBE (Nat.size N + 2) 0)) tAw (List.replicate (K + 1) false)) tAn (List.replicate (K + 1) false)) tDk (List.replicate (K + 1) false)) tP (List.replicate (K + 1) false)) tAH (wide K 0)

/-- The store after `setZ`. -/
def SZ (X : Tape.Store 68) (N K W w : ℕ) : Tape.Store 68 :=
  Function.update (Function.update (Function.update (Function.update
      (Function.update X tQz (List.replicate (W * (N * K)) false))
      tQ (List.replicate (W * (N * K)) false)) tTE (List.replicate (W * w) false))
      tTA (List.replicate (W * (K + 1)) false)) tLc (X tL)

/-- The bound on the charged setup. -/
def C0 (N K b E : ℕ) : ℕ :=
  (20 * (Nat.size N + N + 1) + (20 * (Nat.size K + K + 1) +
      (20 * (Nat.size b + b + 1) + (20 * (Nat.size E + E + 1) + (3 + (5 + (5 + (5 +
      (cLp 0 b 5 + (20 * (b + 1 + 2 ^ b + 1) + (20 * (Nat.size N + 2 + 2 * N + 1) + (3 +
      (cLp 0 b 3 + (3 + (3 + 20 * (Nat.size N + 2 + 2 * N + 1))))))))))))))) +
      ((300 + cLp 0 b 3) + (3 + ((2 + N * (9 + 9 * K)) + (3 + ((2 + 2 ^ b * (9 + 9 * (N * K))) +
      (3 + (3 + ((2 + 2 ^ b * (9 + 9 * (Nat.size N + 2))) + (3 + ((2 + 2 ^ b * (9 + 9 * (K + 1))) +
      (3 + 3))))))))))))

/-- The bound on the longest word after the setup. -/
def Bt (N K b E : ℕ) : ℕ :=
  2 ^ b * E + 2 ^ b * (N * K) + 2 ^ b * Nat.size N + 2 ^ b * K + 3 * 2 ^ b + 3 * N +
    Nat.size N + Nat.size K + Nat.size b + Nat.size E + K + E + b + 4

/-- The bound on the longest word in the main loop. -/
def Bm (N K b E : ℕ) : ℕ :=
  2 ^ b * (N * K) + 2 ^ b * Nat.size N + 2 ^ b * K + 3 * 2 ^ b + 3 * N +
    Nat.size N + Nat.size K + Nat.size b + Nat.size E + K + b + 4

section
variable (s : Tape.Store 68) {N K b E md : ℕ} {L : List ℕ}
  (h0 : s pN = Component.bitsBE (Nat.size N) N) (h1 : s pK = Component.bitsBE (Nat.size K) K)
  (h2 : s pb = Component.bitsBE (Nat.size b) b) (h3 : s pE = Component.bitsBE (Nat.size E) E)
  (hL : s tL = L.flatMap (Component.bitsBE E)) (hLl : L.length = 2 ^ b)
  (hMd : s tMd = Component.bitsBE 1 md) (hz : ∀ i : Fin 68, 6 ≤ i.val → s i = [])
include h0 h1 h2 h3 hz

theorem run_setup :
    run setup s = SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2) := by
  simp only [setup, run_seqs_cons, run_seqs_nil]
  rw [run_setU s h0 h1 h2 h3 (hz tRem (by decide)) (hz tUc (by decide)) (hz tUt (by decide)) (hz tUN (by decide)) (hz tUK (by decide)) (hz tUb (by decide)) (hz tUE (by decide)) (hz tUW (by decide)) (hz tU2N (by decide)) (hz tUD (by decide)) (hz tM2 (by decide)) (hz tCl (by decide)) (hz tYd (by decide)) (hz tDw (by decide)) (hz tWb (by decide))]
  rw [run_setW _ (N := N) (K := K) (b := b) (by simp [h0]) (by simp) (by simp) (by simp) (by simp)]
  rw [run_setZ _ (N := N) (K := K) (W := 2 ^ b) (w := Nat.size N + 2) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp [hz tS1 (by decide)]) (by simp [hz tS2 (by decide)])
    (by simp [hz tQz (by decide)]) (by simp [hz tTE (by decide)]) (by simp [hz tTA (by decide)])
    (by simp)]
  rfl

theorem cnt_setup_le :
    cnt 0 setup s ≤ (20 * (Nat.size N + N + 1) + (20 * (Nat.size K + K + 1) +
      (20 * (Nat.size b + b + 1) + (20 * (Nat.size E + E + 1) + (3 + (5 + (5 + (5 +
      (cLp 0 b 5 + (20 * (b + 1 + 2 ^ b + 1) + (20 * (Nat.size N + 2 + 2 * N + 1) + (3 +
      (cLp 0 b 3 + (3 + (3 + 20 * (Nat.size N + 2 + 2 * N + 1))))))))))))))) +
      ((300 + cLp 0 b 3) + (3 + ((2 + N * (9 + 9 * K)) + (3 + ((2 + 2 ^ b * (9 + 9 * (N * K))) +
      (3 + (3 + ((2 + 2 ^ b * (9 + 9 * (Nat.size N + 2))) + (3 + ((2 + 2 ^ b * (9 + 9 * (K + 1))) +
      (3 + 3)))))))))))) := by
  simp only [setup, seqs, cnt_seq]
  have hU := cnt_setU_le s h0 h1 h2 h3 (hz tRem (by decide)) (hz tUc (by decide)) (hz tUt (by decide)) (hz tUN (by decide)) (hz tUK (by decide)) (hz tUb (by decide)) (hz tUE (by decide)) (hz tUW (by decide)) (hz tU2N (by decide)) (hz tUD (by decide)) (hz tM2 (by decide)) (hz tCl (by decide)) (hz tYd (by decide)) (hz tDw (by decide)) (hz tWb (by decide))
  rw [run_setU s h0 h1 h2 h3 (hz tRem (by decide)) (hz tUc (by decide)) (hz tUt (by decide)) (hz tUN (by decide)) (hz tUK (by decide)) (hz tUb (by decide)) (hz tUE (by decide)) (hz tUW (by decide)) (hz tU2N (by decide)) (hz tUD (by decide)) (hz tM2 (by decide)) (hz tCl (by decide)) (hz tYd (by decide)) (hz tDw (by decide)) (hz tWb (by decide))]
  have hW := cnt_setW_le (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update s
      tUN (List.replicate N true)) tUK (List.replicate K true)) tUb (List.replicate b true))
      tUE (List.replicate E true)) tM2 (Component.bitsBE (Nat.size N + 2) (2 * N)))
      tWb (true :: List.replicate b false)) tUW (List.replicate (2 ^ b) true))
      tU2N (List.replicate (2 * N) true))
      tYd ((Component.bitsBE (Nat.size N + 2) (2 * N)).drop b))
      tDw ((Component.bitsBE (Nat.size N + 2) (2 * N)).take (Nat.size N + 2 - b)))
      tUD (List.replicate (2 * N / 2 ^ b) true)) (b := b) (by simp)
  rw [run_setW _ (N := N) (K := K) (b := b) (by simp [h0]) (by simp) (by simp) (by simp) (by simp)]
  have hZ := cnt_setZ_le (SW (SU s N K b E) N K b) (N := N) (K := K) (W := 2 ^ b)
    (w := Nat.size N + 2) (by simp [SW, SU]) (by simp [SW, SU]) (by simp [SW, SU])
    (by simp [SW, SU]) (by simp [SW, SU]) (by simp [SW, SU, hz tS1 (by decide)])
    (by simp [SW, SU, hz tS2 (by decide)]) (by simp [SW, SU, hz tQz (by decide)])
    (by simp [SW, SU, hz tTE (by decide)]) (by simp [SW, SU, hz tTA (by decide)])
    (by simp [SW, SU])
  exact Nat.add_le_add hU (Nat.add_le_add hW hZ)

end

theorem noGrow_fin : fin.NoGrow := by decide

theorem len_flat_bitsBE (w j : ℕ) (f : ℕ → ℕ) :
    ((List.range j).flatMap fun i => Component.bitsBE w (f i)).length = j * w :=
  flatMap_range_len fun _ _ => Component.length_bitsBE _ _

theorem len_flat_wide (K j : ℕ) (f : ℕ → ℕ) :
    ((List.range j).flatMap fun i => wide K (f i)).length = j * (K + 1) :=
  flatMap_range_len fun _ _ => length_wide _ _

section
variable (s : Tape.Store 68) {N K b E md : ℕ} {L : List ℕ}
  (h0 : s pN = Component.bitsBE (Nat.size N) N) (h1 : s pK = Component.bitsBE (Nat.size K) K)
  (h2 : s pb = Component.bitsBE (Nat.size b) b) (h3 : s pE = Component.bitsBE (Nat.size E) E)
  (hL : s tL = L.flatMap (Component.bitsBE E)) (hLl : L.length = 2 ^ b)
  (hMd : s tMd = Component.bitsBE 1 md) (hz : ∀ i : Fin 68, 6 ≤ i.val → s i = [])
include h0 h1 h2 h3 hL hLl hMd hz

theorem len_L : (s tL).length = 2 ^ b * E := by
  rw [hL]; simp [List.length_flatMap, hLl, Nat.mul_comm]

theorem maxLen_s : maxLen s ≤ 2 ^ b * E + Nat.size N + Nat.size K + Nat.size b + Nat.size E + 1 := by
  have hl := len_L s h0 h1 h2 h3 hL hLl hMd hz
  rw [maxLen_le_iff]
  intro t
  rcases t with ⟨t, ht⟩
  by_cases h6 : 6 ≤ t
  · rw [hz ⟨t, ht⟩ h6]; simp
  · interval_cases t
    · show (s pN).length ≤ _; rw [h0]; simp [Component.length_bitsBE]; omega
    · show (s pK).length ≤ _; rw [h1]; simp [Component.length_bitsBE]; omega
    · show (s pb).length ≤ _; rw [h2]; simp [Component.length_bitsBE]; omega
    · show (s pE).length ≤ _; rw [h3]; simp [Component.length_bitsBE]; omega
    · show (s tL).length ≤ _; omega
    · show (s tMd).length ≤ _; rw [hMd]; simp [Component.length_bitsBE]


set_option maxHeartbeats 4000000 in
theorem maxLen_S3 :
    maxLen (SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2)) ≤ Bt N K b E := by
  have hl := len_L s h0 h1 h2 h3 hL hLl hMd hz
  have hd : 2 * N / 2 ^ b ≤ 2 * N := Nat.div_le_self _ _
  rw [maxLen_le_iff]
  intro t
  fin_cases t <;>
    simp (disch := decide) [SZ, SW, SU, Function.update_apply, h0, h1, h2, h3, hMd, hl,
      Component.length_bitsBE, topM, lowM, oneM, hz, Bt] <;>
    first | omega | (ring_nf; omega) | nlinarith [hd]


theorem run_table_S3 (hN : 0 < N) (hK : 0 < K) :
    run table (SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2)) =
      tabG (n := Nat.size N + 1) N K E (K - b) (2 ^ b)
        (SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2)) (2 ^ b) := by
  have hlt : 2 * N < 2 ^ (Nat.size N + 1) := by
    have := Nat.lt_size_self N
    have e : 2 ^ (Nat.size N + 1) = 2 * 2 ^ Nat.size N := by ring
    omega
  have hl := len_L s h0 h1 h2 h3 hL hLl hMd hz
  exact run_table _ (n := Nat.size N + 1) (N := N) (K := K) (E := E) (r := K - b) (W := 2 ^ b)
    hN hK hlt (by simp [SZ, SW, SU]) (by simp [SZ, SW, SU, hz tCe (by decide)])
    (by simp [SZ, SW, SU]) (by simp [SZ, SW, SU, hl])
    (by simp [SZ, SW, SU, hz tCb (by decide)]) (by simp [SZ, SW, SU]) (by simp [SZ, SW, SU])
    (by simp [SZ, SW, SU]) (by simp [SZ, SW, SU, hz tBt (by decide)]) (by simp [SZ, SW, SU])
    (by simp [SZ, SW, SU, hz tDs (by decide)]) (by simp [SZ, SW, SU]) (by simp [SZ, SW, SU])
    (by simp [SZ, SW, SU]) (by simp [SZ, SW, SU]) (by simp [SZ, SW, SU]) (by simp [SZ, SW, SU])
    (by simp [SZ, SW, SU]) (by simp [SZ, SW, SU]) (by simp [SZ, SW, SU, hz tFx (by decide)])
    (by simp [SZ, SW, SU]) (by simp [SZ, SW, SU])

set_option maxHeartbeats 4000000 in
theorem maxLen_S3' :
    maxLen (Function.update (Function.update (Function.update
      (SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2)) tL []) tLc []) tUE []) ≤
      Bm N K b E := by
  have hd : 2 * N / 2 ^ b ≤ 2 * N := Nat.div_le_self _ _
  rw [maxLen_le_iff]
  intro t
  fin_cases t <;>
    simp (disch := decide) [SZ, SW, SU, Function.update_apply, h0, h1, h2, h3, hMd,
      Component.length_bitsBE, topM, lowM, oneM, hz, Bm] <;>
    first | omega | (ring_nf; omega) | nlinarith [hd]

theorem maxLen_S6 :
    maxLen (Function.update (Function.update (tabG (n := Nat.size N + 1) N K E (K - b) (2 ^ b)
        (SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2)) (2 ^ b)) tLc []) tUE []) ≤
      Bm N K b E := by
  have hl := len_L s h0 h1 h2 h3 hL hLl hMd hz
  have hl3 : ((SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2)) tL).length =
      2 ^ b * E := by simp [SZ, SW, SU, hl]
  have key := (maxLen_le_iff _ _).mp (maxLen_S3' s h0 h1 h2 h3 hL hLl hMd hz)
  generalize SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2) = X at hl3 key
  rw [maxLen_le_iff]
  intro t
  have kt := key t
  by_cases e1 : t = tUE
  · subst e1; simp
  by_cases e2 : t = tLc
  · subst e2; simp
  by_cases e3 : t = tL
  · subst e3; simp [tabG, hl3]
  by_cases e4 : t = tTE
  · subst e4; simp [tabG, len_flat_bitsBE, Bm]; ring_nf; omega
  by_cases e5 : t = tTA
  · subst e5; simp [tabG, len_flat_wide, Bm]; ring_nf; omega
  simp only [Function.update_of_ne e1, Function.update_of_ne e2, Function.update_of_ne e3] at kt
  simpa [tabG, Function.update_of_ne e1, Function.update_of_ne e2, Function.update_of_ne e3,
    Function.update_of_ne e4, Function.update_of_ne e5] using kt

/-- **Two-sided bounds on the time of the program.** -/
theorem time_bounds (hN : 0 < N) (hK : 0 < K) :
    Rtab (2 ^ b * E) (2 ^ b) E (K - b) (Nat.size N + 2) (K + 1) +
        Rmain (2 ^ b * (N * K)) (2 ^ b) N (Nat.size N + 2) (K + 1) K (2 * N / 2 ^ b) ≤
      exactTime prog s ∧
    exactTime prog s ≤
      (2 ^ b * E + Nat.size N + Nat.size K + Nat.size b + Nat.size E + 1 + C0 N K b E + 1) *
          C0 N K b E +
        (Rtab (Bt N K b E) (2 ^ b) E (K - b) (Nat.size N + 2) (K + 1) +
        (2 * (Bt N K b E + 0) + 3 + (2 * (Bt N K b E + 0) + 3 +
        (Rmain (Bm N K b E) (2 ^ b) N (Nat.size N + 2) (K + 1) K (2 * N / 2 ^ b) +
          64 * (2 * Bm N K b E + 3))))) := by
  have hl := len_L s h0 h1 h2 h3 hL hLl hMd hz
  have hset : exactTime setup s ≤
      (2 ^ b * E + Nat.size N + Nat.size K + Nat.size b + Nat.size E + 1 + C0 N K b E + 1) *
        C0 N K b E := by
    have hc : cnt 0 setup s ≤ C0 N K b E := cnt_setup_le s h0 h1 h2 h3 hz
    have hm := maxLen_s s h0 h1 h2 h3 hL hLl hMd hz
    exact (exactTime_le_grow setup s).trans (Nat.mul_le_mul (by omega) hc)
  have h3m := maxLen_S3 s h0 h1 h2 h3 hL hLl hMd hz
  have h6m := maxLen_S6 s h0 h1 h2 h3 hL hLl hMd hz
  have h4m := maxLen_run_noGrow noGrow_table
    (SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2))
  have lUW : ((SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2)) tUW).length = 2 ^ b := by
    simp [SZ, SW, SU]
  have lUE : ((SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2)) tUE).length = E := by
    simp [SZ, SW, SU]
  have lUKb : ((SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2)) tUKb).length = K - b := by
    simp [SZ, SW, SU]
  have lTw : ((SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2)) tTw).length =
      Nat.size N + 2 := by simp [SZ, SW, SU]
  have lTa : ((SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2)) tTa).length = K + 1 := by
    simp [SZ, SW, SU]
  have lUN : ((SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2)) tUN).length = N := by
    simp [SZ, SW, SU]
  have lUK : ((SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2)) tUK).length = K := by
    simp [SZ, SW, SU]
  have lUD : ((SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2)) tUD).length =
      2 * N / 2 ^ b := by simp [SZ, SW, SU]
  have lLc : ((SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2)) tLc).length =
      2 ^ b * E := by simp [SZ, SW, SU, hl]
  have lQz : ((SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2)) tQz).length =
      2 ^ b * (N * K) := by simp [SZ, SW, SU]
  have htU := exactTime_le_cnt table _ (maxLe_of_noGrow table noGrow_table _ h3m)
  have htL := cnt_le_exactTime table (SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2))
    (maxGe_of_preserves (c := tLc) table rfl (preserves_of_preservesB (by decide)) _)
  rw [cnt_table, lUW, lUE, lUKb, lTw, lTa] at htU htL
  rw [lLc] at htL
  rw [run_table_S3 s h0 h1 h2 h3 hL hLl hMd hz hN hK] at h4m
  simp only [prog, seqs, exactTime_seq]
  rw [run_setup s h0 h1 h2 h3 hz, run_table_S3 s h0 h1 h2 h3 hL hLl hMd hz hN hK]
  simp only [run_prim, Prim.apply]
  generalize SZ (SW (SU s N K b E) N K b) N K (2 ^ b) (Nat.size N + 2) = S3 at *
  have hmU := exactTime_le_cnt mainLoop _ (maxLe_of_noGrow mainLoop noGrow_mainLoop _ h6m)
  have hmL := cnt_le_exactTime mainLoop _
    (maxGe_of_preserves (c := tQz) mainLoop rfl (preserves_of_preservesB (by decide))
      (Function.update (Function.update (tabG (n := Nat.size N + 1) N K E (K - b) (2 ^ b) S3
        (2 ^ b)) tLc []) tUE []))
  rw [cnt_mainLoop] at hmU hmL
  have hfU := exactTime_le_cnt fin _ (maxLe_of_noGrow fin noGrow_fin _
    ((maxLen_run_noGrow noGrow_mainLoop _).trans h6m))
  rw [cnt_fin] at hfU
  have hc1 : maxLen (Function.update (tabG (n := Nat.size N + 1) N K E (K - b) (2 ^ b) S3
      (2 ^ b)) tLc []) ≤ Bt N K b E :=
    maxLen_update_le _ _ _ (h4m.trans h3m) (by simp)
  set S6 := Function.update (Function.update (tabG (n := Nat.size N + 1) N K E (K - b) (2 ^ b) S3
        (2 ^ b)) tLc []) tUE [] with hS6
  have mUW : (S6 tUW).length = 2 ^ b := by simp [hS6, tabG, lUW]
  have mUN : (S6 tUN).length = N := by simp [hS6, tabG, lUN]
  have mTw : (S6 tTw).length = Nat.size N + 2 := by simp [hS6, tabG, lTw]
  have mTa : (S6 tTa).length = K + 1 := by simp [hS6, tabG, lTa]
  have mUK : (S6 tUK).length = K := by simp [hS6, tabG, lUK]
  have mUD : (S6 tUD).length = 2 * N / 2 ^ b := by simp [hS6, tabG, lUD]
  have mQz : (S6 tQz).length = 2 ^ b * (N * K) := by simp [hS6, tabG, lQz]
  rw [mUW, mUN, mTw, mTa, mUK, mUD] at hmU hmL
  rw [mQz] at hmL
  simp only [exactTime_prim, pad_clear]
  have hc0 := h4m.trans h3m
  constructor
  · omega
  · omega

end

end SigabaNeo.Circuit.RingOps.LutTM
