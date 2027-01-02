import SigabaNeoStd.Circuit.RingOps.Impl.RingAutUpper

/-!
# `Aut` on column primitives: the step bounds of the branches `K = 0` and `N = 0`
-/

namespace SigabaNeo.Circuit.RingOps

namespace AutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic SigabaNeo.ComponentMachines.Automorphism
open SigabaNeo.Lattices (gGen)

theorem Rx_ge (M w e : ℕ) : e * (w + 1) * M ≤ Rx M w e := by
  have h : (w + 1) * M ≤ 2 * M + 4 + Re M w := by unfold Re; nlinarith
  have := Nat.mul_le_mul_left e h
  rw [← Nat.mul_assoc] at this
  unfold Rx; omega

/-! ### The common prefix with a general length bound -/

section Prefix

variable {n N K W j neg : ℕ} {X : List Bool} {L : ℕ}

theorem g_setUn (hn : 1 ≤ n) (hM : maxLen (store0 n N K W j neg X) ≤ L) (hnL : n ≤ L) :
    exactTime setUn (store0 n N K W j neg X) ≤ 60 * (n * (L + 1)) := by
  have e0 : store0 n N K W j neg X 0 = pw n := rfl
  have h := time_unary (store0 n N K W j neg X) (src := 0) (dst := 10) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [store0]) (by simp [store0]) (by simp [store0]) (by simp [store0])
    hM (by rw [e0, bitsVal_pw]; omega)
  rw [e0, bitsVal_pw, length_bw] at h
  have := size_le' n
  refine h.trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem g_s1 (hM : maxLen (store0 n N K W j neg X) ≤ L) (hnL : n ≤ L) :
    maxLen (Function.update (store0 n N K W j neg X) 10 (rep n)) ≤ L :=
  maxLen_update_le _ _ _ hM (by simp only [List.length_replicate]; omega)

theorem g_setQ (hM : maxLen (store0 n N K W j neg X) ≤ L) (hnL : n ≤ L) :
    exactTime setQ (Function.update (store0 n N K W j neg X) 10 (rep n)) ≤ 200 * (L + 1) :=
  (u_lf setQ (by simp [setQ, seqs, setZero, LoopFree]) rfl (k := 8) rfl (g_s1 hM hnL)).trans
    (Nat.mul_le_mul_right _ (by norm_num))

theorem g_setE (hM : maxLen (store0 n N K W j neg X) ≤ L) (hnL : n ≤ L)
    (hNL : Nat.size N + 3 ≤ L) :
    exactTime setE (run setQ (Function.update (store0 n N K W j neg X) 10 (rep n))) ≤
      2200 * ((Nat.size W + Nat.size j + 1) * (L + 1)) := by
  rw [run_setQ _ (N := N) (by simp [store0])]
  have hm := maxLen_update_le _ 13 (bw (Nat.size N + 3) 1) (maxLen_update_le _ 12
    (bw (Nat.size N + 3) (2 * N)) (g_s1 hM hnL) (by rw [length_bw]; omega))
    (by rw [length_bw]; omega)
  refine (time_setE _ hm).trans ?_
  have e3 : Function.update (Function.update (Function.update (store0 n N K W j neg X) 10 (rep n))
      12 (bw (Nat.size N + 3) (2 * N))) 13 (bw (Nat.size N + 3) 1) 3 = pw W := by simp [store0]
  have e4 : Function.update (Function.update (Function.update (store0 n N K W j neg X) 10 (rep n))
      12 (bw (Nat.size N + 3) (2 * N))) 13 (bw (Nat.size N + 3) 1) 4 = pw j := by simp [store0]
  rw [e3, e4, length_bw, length_bw]
  exact scaleL (d := 11) (by omega)

end Prefix

/-! ### `K = 0` -/

section K0

variable {n N W j neg : ℕ}

/-- The length bound of the branch `K = 0`. -/
def L0 (n N W j neg : ℕ) : ℕ :=
  n + Nat.size n + Nat.size N + Nat.size W + Nat.size j + Nat.size neg + 8

/-- The tapes before the exponent loop. -/
def sK0 (n N W j neg : ℕ) : Tape.Store 59 :=
  Function.update (stT n N 0 W j neg []) 14 (bw (Nat.size N + 3) 1)

/-- The invariant of the exponent loop. -/
def Qe (N W j neg : ℕ) (t : Tape.Store 59) : Prop :=
  t 12 = bw (Nat.size N + 3) (2 * N) ∧ t 13 = bw (Nat.size N + 3) 1 ∧
    t 14 = bw (Nat.size N + 3) 1 ∧ t 15 = eW W j neg ∧ t 17 = [] ∧ t 18 = [] ∧ t 19 = [] ∧
    t 20 = [] ∧ t 21 = [] ∧ t 22 = [] ∧ t 23 = []

theorem qe_step (hN : 1 ≤ N) (t : Tape.Store 59) (h : Qe N W j neg t) :
    Qe N W j neg (roundStep 11 expo t) := by
  obtain ⟨h12, h13, h14, h15, h17, h18, h19, h20, h21, h22, h23⟩ := h
  simp only [roundStep]
  rw [run_expo _ (w := Nat.size N + 2) (Q := 2 * N) (G := 1) (E := eW W j neg)
    (two_mul_lt_size2 N) (by omega) (by omega) (by simp [tailAt, h12]) (by simp [tailAt, h13])
    (by simp [tailAt, h14]) (by simp [tailAt, h15]) (by simp [tailAt, h17])
    (by simp [tailAt, h18]) (by simp [tailAt, h19]) (by simp [tailAt, h20])
    (by simp [tailAt, h21]) (by simp [tailAt, h22]) (by simp [tailAt, h23])]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [tailAt, *]

theorem qe_cnt (M : ℕ) (hN : 1 ≤ N) (t : Tape.Store 59) (h : Qe N W j neg t) :
    cnt M expo (tailAt 11 t) = Rx M (Nat.size N + 2) (eW W j neg).length := by
  obtain ⟨h12, h13, h14, h15, h17, h18, h19, h20, h21, h22, h23⟩ := h
  exact cnt_expo _ _ (w := Nat.size N + 2) (Q := 2 * N) (G := 1) (E := eW W j neg)
    (two_mul_lt_size2 N) (by omega) (by omega) (by simp [tailAt, h12]) (by simp [tailAt, h13])
    (by simp [tailAt, h14]) (by simp [tailAt, h15]) (by simp [tailAt, h17])
    (by simp [tailAt, h18]) (by simp [tailAt, h19]) (by simp [tailAt, h20])
    (by simp [tailAt, h21]) (by simp [tailAt, h23])
    (by rw [← List.length_pos_iff, length_eW]; omega)

theorem cnt_loopK0 (M : ℕ) (hN : 1 ≤ N) (hn : 1 ≤ n) :
    cnt M (cloop 11 10 expo) (sK0 n N W j neg) =
      2 * M + 4 + n * (2 * M + 4 + Rx M (Nat.size N + 2) (Nat.size W + Nat.size j + 1)) := by
  rw [cnt_cloop_pos M 11 10 expo (Qe N W j neg) _ (qe_step hN) (qe_cnt M hN) _
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sK0, stT, store0])
    (by simp [sK0, stT]; omega)]
  simp [sK0, stT, length_eW]

theorem eT_prog_K0 (hN : 1 ≤ N) :
    exactTime prog (store0 n N 0 W j neg []) = exactTime setUn (store0 n N 0 W j neg []) + 1 +
      exactTime setQ (Function.update (store0 n N 0 W j neg []) 10 (rep n)) +
      exactTime setE (run setQ (Function.update (store0 n N 0 W j neg []) 10 (rep n))) + 1 +
      exactTime pK0 (stT n N 0 W j neg []) := by
  have h1 : exactTime prog (store0 n N 0 W j neg []) =
      exactTime setUn (store0 n N 0 W j neg []) +
      exactTime (.ifBlank 1 pN0 pMain) (run setUn (store0 n N 0 W j neg [])) := rfl
  rw [h1, run_setUn, eT_ifBlank, if_neg (by simpa [store0] using pw_ne_nil hN)]
  have h2 : exactTime pMain (Function.update (store0 n N 0 W j neg []) 10 (rep n)) =
      exactTime setQ (Function.update (store0 n N 0 W j neg []) 10 (rep n)) +
      (exactTime setE (run setQ (Function.update (store0 n N 0 W j neg []) 10 (rep n))) +
      exactTime (.ifBlank 2 pK0 pK1) (run (seq setQ setE)
        (Function.update (store0 n N 0 W j neg []) 10 (rep n)))) := rfl
  rw [h2, run_pre hN, eT_ifBlank, if_pos (by simp [stT, store0, pw_zero])]
  ring

theorem eT_pK0 :
    exactTime pK0 (stT n N 0 W j neg []) = exactTime (.prim (.copy 14 13)) (stT n N 0 W j neg []) +
      (exactTime (cloop 11 10 expo) (sK0 n N W j neg) +
        exactTime clr7 (run (cloop 11 10 expo) (sK0 n N W j neg))) := by
  have e : sK0 n N W j neg = run (.prim (.copy 14 13)) (stT n N 0 W j neg []) := by
    rw [run_copy]; simp [sK0, stT]
  rw [e]; rfl

theorem maxLen_stT0 :
    maxLen (stT n N 0 W j neg []) ≤ L0 n N W j neg := by
  have h0 := maxLen_store0 n N 0 W j neg []
  simp only [List.length_nil, Nat.size_zero, Nat.add_zero] at h0
  simp only [stT]
  repeat' (with_reducible apply maxLen_update_le)
  all_goals first
    | (unfold L0; omega)
    | (simp [Component.length_bitsBE]; unfold L0; omega)

theorem maxLen_store0K0 : maxLen (store0 n N 0 W j neg []) ≤ L0 n N W j neg := by
  have h0 := maxLen_store0 n N 0 W j neg []
  simp only [List.length_nil, Nat.size_zero, Nat.add_zero] at h0
  unfold L0; omega

theorem exactTime_K0_le (hN : 1 ≤ N) (hn : 1 ≤ n) :
    exactTime prog (store0 n N 0 W j neg []) ≤
      5000 * (n * ((Nat.size W + Nat.size j + 1) * (Nat.size N + 2 + 1) * (L0 n N W j neg + 1))) := by
  rw [eT_prog_K0 hN]
  have hM := maxLen_store0K0 (n := n) (N := N) (W := W) (j := j) (neg := neg)
  have hnL : n ≤ L0 n N W j neg := by unfold L0; omega
  have h1 := g_setUn hn hM hnL
  have h2 := g_setQ hM hnL
  have h3 := g_setE hM hnL (by unfold L0; omega)
  have h4 : exactTime pK0 (stT n N 0 W j neg []) ≤ cnt (L0 n N W j neg) pK0 (stT n N 0 W j neg []) :=
    eT_noGrow _ (by decide) maxLen_stT0
  have e4 : cnt (L0 n N W j neg) pK0 (stT n N 0 W j neg []) =
      cnt (L0 n N W j neg) (.prim (.copy 14 13)) (stT n N 0 W j neg []) +
      (cnt (L0 n N W j neg) (cloop 11 10 expo) (sK0 n N W j neg) +
        cnt (L0 n N W j neg) clr7 (run (cloop 11 10 expo) (sK0 n N W j neg))) := by
    have e : sK0 n N W j neg = run (.prim (.copy 14 13)) (stT n N 0 W j neg []) := by
      rw [run_copy]; simp [sK0, stT]
    rw [e]; rfl
  rw [e4, cnt_prim', cnt_loopK0 _ hN hn] at h4
  have h5 := cnt_le_loopFree (L0 n N W j neg) clr7 (by simp [clr7, seqs, LoopFree])
    (run (cloop 11 10 expo) (sK0 n N W j neg))
  rw [show pcount clr7 = 52 from rfl] at h5
  have r := Rx_le (L0 n N W j neg) (Nat.size N + 2) (Nat.size W + Nat.size j + 1) (by omega)
  simp only [Prim.pad] at h4
  generalize Rx (L0 n N W j neg) (Nat.size N + 2) (Nat.size W + Nat.size j + 1) = R at h4 r
  generalize cnt (L0 n N W j neg) clr7 (run (cloop 11 10 expo) (sK0 n N W j neg)) = Cc at h4 h5
  generalize hA : (Nat.size W + Nat.size j + 1) * (Nat.size N + 2 + 1) = A at r ⊢
  have hE : Nat.size W + Nat.size j + 1 ≤ A := by rw [← hA]; nlinarith
  have c0 := Nat.mul_le_mul_right (L0 n N W j neg + 1) hE
  generalize L0 n N W j neg = L at *
  have hA1 : 1 ≤ A := by omega
  have c1 : L + 1 ≤ A * (L + 1) := Nat.le_mul_of_pos_left _ hA1
  have c2 : A * (L + 1) ≤ n * (A * (L + 1)) := Nat.le_mul_of_pos_left _ hn
  have c3 : n * (L + 1) ≤ n * (A * (L + 1)) := Nat.mul_le_mul_left _ c1
  have c4 : n * (2 * L + 4 + R) ≤ n * (4 * (A * (L + 1)) + 300 * (A * (L + 1))) :=
    Nat.mul_le_mul_left _ (by omega)
  have e5 : n * (4 * (A * (L + 1)) + 300 * (A * (L + 1))) = 304 * (n * (A * (L + 1))) := by ring
  omega

theorem le_exactTime_K0 (hN : 1 ≤ N) (hn : 1 ≤ n) :
    n * ((Nat.size W + Nat.size j + 1) * (Nat.size N + 2 + 1) *
      (n + Nat.size n + Nat.size N + Nat.size W + Nat.size j + Nat.size neg)) ≤
      6 * exactTime prog (store0 n N 0 W j neg []) := by
  have hT : exactTime (cloop 11 10 expo) (sK0 n N W j neg) ≤
      exactTime prog (store0 n N 0 W j neg []) := by
    rw [eT_prog_K0 hN, eT_pK0]; omega
  have key : ∀ c : Fin 59, (cloop 11 10 expo).preservesB c = true →
      n * ((Nat.size W + Nat.size j + 1) * (Nat.size N + 2 + 1) * (sK0 n N W j neg c).length) ≤
        exactTime (cloop 11 10 expo) (sK0 n N W j neg) := by
    intro c hc
    have h1 := cnt_le_exactTime _ _ (maxGe_of_preserves (cloop 11 10 expo)
      (coinFree_of_noGrow (by decide)) (preserves_of_preservesB hc) (sK0 n N W j neg))
    rw [cnt_loopK0 _ hN hn] at h1
    have h2 := Rx_ge (sK0 n N W j neg c).length (Nat.size N + 2) (Nat.size W + Nat.size j + 1)
    have h3 := Nat.mul_le_mul_left n h2
    have h4 : n * Rx (sK0 n N W j neg c).length (Nat.size N + 2) (Nat.size W + Nat.size j + 1) ≤
        n * (2 * (sK0 n N W j neg c).length + 4 + Rx (sK0 n N W j neg c).length (Nat.size N + 2)
          (Nat.size W + Nat.size j + 1)) := Nat.mul_le_mul_left n (by omega)
    omega
  have l10 := key 10 (by decide)
  have l0 := key 0 (by decide)
  have l1 := key 1 (by decide)
  have l3 := key 3 (by decide)
  have l4 := key 4 (by decide)
  have l5 := key 5 (by decide)
  have c10 : (sK0 n N W j neg 10).length = n := by simp [sK0, stT, store0]
  have c0 : (sK0 n N W j neg 0).length = Nat.size n := by simp [sK0, stT, store0]
  have c1 : (sK0 n N W j neg 1).length = Nat.size N := by simp [sK0, stT, store0]
  have c3 : (sK0 n N W j neg 3).length = Nat.size W := by simp [sK0, stT, store0]
  have c4 : (sK0 n N W j neg 4).length = Nat.size j := by simp [sK0, stT, store0]
  have c5 : (sK0 n N W j neg 5).length = Nat.size neg := by simp [sK0, stT, store0]
  rw [c10] at l10; rw [c0] at l0; rw [c1] at l1; rw [c3] at l3; rw [c4] at l4; rw [c5] at l5
  generalize (Nat.size W + Nat.size j + 1) * (Nat.size N + 2 + 1) = A at *
  have e : n * (A * (n + Nat.size n + Nat.size N + Nat.size W + Nat.size j + Nat.size neg)) =
      n * (A * n) + n * (A * Nat.size n) + n * (A * Nat.size N) + n * (A * Nat.size W) +
      n * (A * Nat.size j) + n * (A * Nat.size neg) := by ring
  omega

end K0

/-! ### `N = 0` -/

section N0

variable {n K W j neg : ℕ}

/-- The length bound of the branch `N = 0`. -/
def L1 (n K W j neg : ℕ) : ℕ :=
  n + Nat.size n + Nat.size K + Nat.size W + Nat.size j + Nat.size neg

theorem eT_prog_N0 :
    exactTime prog (store0 n 0 K W j neg []) = exactTime setUn (store0 n 0 K W j neg []) + 1 +
      exactTime pN0 (Function.update (store0 n 0 K W j neg []) 10 (rep n)) := by
  have h1 : exactTime prog (store0 n 0 K W j neg []) =
      exactTime setUn (store0 n 0 K W j neg []) +
      exactTime (.ifBlank 1 pN0 pMain) (run setUn (store0 n 0 K W j neg [])) := rfl
  rw [h1, run_setUn, eT_ifBlank, if_pos (by simp [store0, pw_zero])]
  ring

theorem cnt_skipLoop (M : ℕ) (hn : 1 ≤ n) :
    cnt M (cloop 11 10 skip) (Function.update (store0 n 0 K W j neg []) 10 (rep n)) =
      2 * M + 4 + n * (2 * M + 4 + (2 * M + 3)) := by
  rw [cnt_cloop_const M 11 10 skip (2 * M + 3) (fun t => by simp [skip, cnt, Prim.pad]) _
    (by simp; omega)]
  simp

theorem exactTime_N0_le (hn : 1 ≤ n) :
    exactTime prog (store0 n 0 K W j neg []) ≤ 100 * (n * (L1 n K W j neg + 1)) := by
  rw [eT_prog_N0]
  have hM : maxLen (store0 n 0 K W j neg []) ≤ L1 n K W j neg := by
    have h0 := maxLen_store0 n 0 K W j neg []
    simp only [List.length_nil, Nat.size_zero, Nat.add_zero] at h0
    unfold L1; omega
  have hnL : n ≤ L1 n K W j neg := by unfold L1; omega
  have h1 := g_setUn hn hM hnL
  have h2 : exactTime pN0 (Function.update (store0 n 0 K W j neg []) 10 (rep n)) ≤
      cnt (L1 n K W j neg) pN0 (Function.update (store0 n 0 K W j neg []) 10 (rep n)) :=
    eT_noGrow _ (by decide) (g_s1 hM hnL)
  have e2 : cnt (L1 n K W j neg) pN0 (Function.update (store0 n 0 K W j neg []) 10 (rep n)) =
      cnt (L1 n K W j neg) (cloop 11 10 skip) (Function.update (store0 n 0 K W j neg []) 10 (rep n)) +
        (2 * (L1 n K W j neg + 0) + 3) := rfl
  rw [e2, cnt_skipLoop _ hn] at h2
  generalize L1 n K W j neg = L at *
  have c : n * (2 * L + 4 + (2 * L + 3)) ≤ 7 * (n * (L + 1)) := by
    have : n * (2 * L + 4 + (2 * L + 3)) = n * (4 * L + 7) := by ring
    rw [this]; nlinarith
  have c2 : L + 1 ≤ n * (L + 1) := Nat.le_mul_of_pos_left _ hn
  omega

theorem le_exactTime_N0 (hn : 1 ≤ n) :
    n * (n + Nat.size n + Nat.size K + Nat.size W + Nat.size j + Nat.size neg) ≤
      6 * exactTime prog (store0 n 0 K W j neg []) := by
  have hT : exactTime (cloop 11 10 skip) (Function.update (store0 n 0 K W j neg []) 10 (rep n)) ≤
      exactTime prog (store0 n 0 K W j neg []) := by
    rw [eT_prog_N0]
    show _ ≤ _ + 1 + (exactTime (cloop 11 10 skip) _ + _)
    omega
  have key : ∀ c : Fin 59, (cloop 11 10 skip).preservesB c = true →
      n * (Function.update (store0 n 0 K W j neg []) 10 (rep n) c).length ≤
        exactTime (cloop 11 10 skip) (Function.update (store0 n 0 K W j neg []) 10 (rep n)) := by
    intro c hc
    have h1 := cnt_le_exactTime _ _ (maxGe_of_preserves (cloop 11 10 skip)
      (coinFree_of_noGrow (by decide)) (preserves_of_preservesB hc)
      (Function.update (store0 n 0 K W j neg []) 10 (rep n)))
    rw [cnt_skipLoop _ hn] at h1
    have : n * (Function.update (store0 n 0 K W j neg []) 10 (rep n) c).length ≤
        n * (2 * (Function.update (store0 n 0 K W j neg []) 10 (rep n) c).length + 4 +
          (2 * (Function.update (store0 n 0 K W j neg []) 10 (rep n) c).length + 3)) :=
      Nat.mul_le_mul_left n (by omega)
    omega
  have l10 := key 10 (by decide)
  have l0 := key 0 (by decide)
  have l2 := key 2 (by decide)
  have l3 := key 3 (by decide)
  have l4 := key 4 (by decide)
  have l5 := key 5 (by decide)
  simp only [Function.update_self, List.length_replicate] at l10
  have c0 : (Function.update (store0 n 0 K W j neg []) 10 (rep n) 0).length = Nat.size n := by
    simp [store0]
  have c2 : (Function.update (store0 n 0 K W j neg []) 10 (rep n) 2).length = Nat.size K := by
    simp [store0]
  have c3 : (Function.update (store0 n 0 K W j neg []) 10 (rep n) 3).length = Nat.size W := by
    simp [store0]
  have c4 : (Function.update (store0 n 0 K W j neg []) 10 (rep n) 4).length = Nat.size j := by
    simp [store0]
  have c5 : (Function.update (store0 n 0 K W j neg []) 10 (rep n) 5).length = Nat.size neg := by
    simp [store0]
  rw [c0] at l0; rw [c2] at l2; rw [c3] at l3; rw [c4] at l4; rw [c5] at l5
  have e : n * (n + Nat.size n + Nat.size K + Nat.size W + Nat.size j + Nat.size neg) =
      n * n + n * Nat.size n + n * Nat.size K + n * Nat.size W + n * Nat.size j +
        n * Nat.size neg := by ring
  omega

end N0

end AutTM

end SigabaNeo.Circuit.RingOps
