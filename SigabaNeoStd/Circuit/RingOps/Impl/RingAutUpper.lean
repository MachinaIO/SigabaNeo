import SigabaNeoStd.Circuit.RingOps.Impl.RingAutMain

/-!
# `Aut` on column primitives: the step bounds of the main branch
-/

namespace SigabaNeo.Circuit.RingOps

namespace AutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic SigabaNeo.ComponentMachines.Automorphism
open SigabaNeo.Lattices (gGen)

/-- The steps per element and unit of word length. -/
def Af (N K W j : ℕ) : ℕ :=
  (Nat.size W + Nat.size j + 1) * (Nat.size N + 2 + 1) + N * N * K + 1

theorem length_eW (W j neg : ℕ) : (eW W j neg).length = Nat.size W + Nat.size j + 1 :=
  length_bw _ _

theorem scaleL {a M B c d : ℕ} (h : M ≤ d * B) : c * a * M ≤ (c * d) * (a * B) := by
  calc c * a * M ≤ c * a * (d * B) := Nat.mul_le_mul_left _ h
    _ = (c * d) * (a * B) := by ring

theorem u_lf (p : Prog 59) (hp : p.LoopFree) (hc : p.CoinFree) {k : ℕ} (hk : pcount p = k)
    {L : ℕ} {s : Tape.Store 59} (hs : maxLen s ≤ L) :
    exactTime p s ≤ (2 * k * k + 5 * k) * (L + 1) := by
  have h := exactTime_le_loopFree p hp hc hs
  rw [hk] at h
  refine h.trans ?_
  have e1 : (2 * k * k + 5 * k) * (L + 1) = k * (2 * (L + k) + 5) + (2 * k * k * L + 3 * k * L) := by
    ring
  omega

section Upper

variable {n N K W j neg : ℕ} {X : List Bool}

theorem u_setUn (hn : 1 ≤ n) (hX : X.length = n * (N * K)) :
    exactTime setUn (store0 n N K W j neg X) ≤ 60 * (n * (Lb n N K W j neg + 1)) := by
  have e0 : store0 n N K W j neg X 0 = pw n := rfl
  have h := time_unary (store0 n N K W j neg X) (src := 0) (dst := 10) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [store0]) (by simp [store0]) (by simp [store0]) (by simp [store0])
    (maxLen_store0_Lb hX) (by rw [e0, bitsVal_pw]; unfold Lb; omega)
  rw [e0, bitsVal_pw, length_bw] at h
  have := size_le' n
  refine h.trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem maxLen_s1 (hn : 1 ≤ n) (hX : X.length = n * (N * K)) :
    maxLen (Function.update (store0 n N K W j neg X) 10 (rep n)) ≤ Lb n N K W j neg :=
  maxLen_update_le _ _ _ (maxLen_store0_Lb hX) (by simp only [List.length_replicate]; unfold Lb; omega)

theorem u_setQ (hn : 1 ≤ n) (hX : X.length = n * (N * K)) :
    exactTime setQ (Function.update (store0 n N K W j neg X) 10 (rep n)) ≤
      200 * (Lb n N K W j neg + 1) :=
  (u_lf setQ (by simp [setQ, seqs, setZero, LoopFree]) rfl (k := 8) rfl (maxLen_s1 hn hX)).trans
    (Nat.mul_le_mul_right _ (by norm_num))

theorem u_setE (hn : 1 ≤ n) (hX : X.length = n * (N * K)) :
    exactTime setE (run setQ (Function.update (store0 n N K W j neg X) 10 (rep n))) ≤
      2200 * ((Nat.size W + Nat.size j + 1) * (Lb n N K W j neg + 1)) := by
  rw [run_setQ _ (N := N) (by simp [store0])]
  have hm := maxLen_update_le _ 13 (bw (Nat.size N + 3) 1) (maxLen_update_le _ 12
    (bw (Nat.size N + 3) (2 * N)) (maxLen_s1 (W := W) (j := j) (neg := neg) hn hX)
    (by rw [length_bw]; unfold Lb; omega)) (by rw [length_bw]; unfold Lb; omega)
  refine (time_setE _ hm).trans ?_
  have e3 : Function.update (Function.update (Function.update (store0 n N K W j neg X) 10 (rep n))
      12 (bw (Nat.size N + 3) (2 * N))) 13 (bw (Nat.size N + 3) 1) 3 = pw W := by simp [store0]
  have e4 : Function.update (Function.update (Function.update (store0 n N K W j neg X) 10 (rep n))
      12 (bw (Nat.size N + 3) (2 * N))) 13 (bw (Nat.size N + 3) 1) 4 = pw j := by simp [store0]
  rw [e3, e4, length_bw, length_bw]
  exact scaleL (d := 11) (by omega)

theorem u_setU (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hX : X.length = n * (N * K)) :
    exactTime setU (stT n N K W j neg X) ≤ 300 * (Af N K W j * (Lb n N K W j neg + 1)) := by
  have hm := (maxLen_sT (W := W) (j := j) (neg := neg) hN hK hn hX).1
  have h := time_setU (stT n N K W j neg X) (N := N) (K := K) (by simp [stT, store0])
    (by simp [stT, store0]) (by simp [stT]) (by simp [stT, store0]) (by simp [stT, store0])
    (by simp [stT, store0]) (by simp [stT, store0]) (by simp [stT, store0]) (by simp [stT, store0])
    hm (by unfold Lb; omega) (by unfold Lb; omega)
  refine h.trans ?_
  have a1 : K ≤ N * N * K := Nat.le_mul_of_pos_left _ (Nat.mul_pos hN hN)
  have a2 : N ≤ N * N * K := by
    calc N ≤ N * N := Nat.le_mul_of_pos_left _ hN
      _ ≤ N * N * K := Nat.le_mul_of_pos_right _ hK
  have := size_le' N; have := size_le' K
  have hA : N * N * K + 1 ≤ Af N K W j := by unfold Af; omega
  have b1 := Nat.mul_le_mul_right (Lb n N K W j neg + 1)
    (show 20 * (Nat.size K + K + 1) ≤ 60 * Af N K W j by omega)
  have b2 := Nat.mul_le_mul_right (Lb n N K W j neg + 1)
    (show 20 * (Nat.size N + N + 1) ≤ 60 * Af N K W j by omega)
  have b3 := Nat.mul_le_mul_right (Lb n N K W j neg + 1)
    (show 20 * (Nat.size N + 3 + 2 * N + 1) ≤ 180 * Af N K W j by omega)
  have e : 300 * (Af N K W j * (Lb n N K W j neg + 1)) = 60 * Af N K W j * (Lb n N K W j neg + 1) +
      60 * Af N K W j * (Lb n N K W j neg + 1) + 180 * Af N K W j * (Lb n N K W j neg + 1) := by
    ring
  omega

theorem u_setG (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hX : X.length = n * (N * K)) :
    exactTime setG (sT1 n N K W j neg X) ≤ 3000 * (Af N K W j * (Lb n N K W j neg + 1)) := by
  have hm := (maxLen_sT (W := W) (j := j) (neg := neg) hN hK hn hX).2.1
  have h := time_setG (sT1 n N K W j neg X) (N := N) (W := W) hN (by simp [sT1, stT, store0])
    (by simp [sT1, stT, store0]) (by simp [sT1, stT]) (by simp [sT1, stT]) (by simp [sT1])
    (by simp [sT1, stT, store0]) (by simp [sT1, stT, store0]) (by simp [sT1, stT, store0])
    (by simp [sT1, stT, store0]) (by simp [sT1, stT, store0]) (by simp [sT1, stT, store0])
    (by simp [sT1, stT, store0]) (by simp [sT1, stT, store0]) (by simp [sT1, stT, store0])
    (by simp [sT1, stT, store0]) hm (by unfold Lb; omega)
  refine h.trans ?_
  have a2 : N ≤ N * N * K := by
    calc N ≤ N * N := Nat.le_mul_of_pos_left _ hN
      _ ≤ N * N * K := Nat.le_mul_of_pos_right _ hK
  have := size_le' N
  have hA : N * N * K + 1 ≤ Af N K W j := by unfold Af; omega
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem u_expo (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hX : X.length = n * (N * K)) :
    exactTime expo (sT2 n N K W j neg X) ≤ 300 * (Af N K W j * (Lb n N K W j neg + 1)) := by
  have hm := (maxLen_sT (W := W) (j := j) (neg := neg) hN hK hn hX).2.2.1
  refine (eT_noGrow expo (by decide) hm).trans ?_
  rw [cnt_expo _ _ (w := Nat.size N + 2) (Q := 2 * N) (G := sG N W) (E := eW W j neg)
    (two_mul_lt_size2 N) (by omega) (Nat.mod_lt _ (by omega)) (by simp [sT2, sT1, stT])
    (by simp [sT2, sT1, stT]) (by simp [sT2]) (by simp [sT2, sT1, stT])
    (by simp [sT2, sT1, stT, store0]) (by simp [sT2, sT1, stT, store0])
    (by simp [sT2, sT1, stT, store0]) (by simp [sT2, sT1, stT, store0])
    (by simp [sT2, sT1, stT, store0]) (by simp [sT2, sT1, stT, store0])
    (by rw [← List.length_pos_iff, length_eW]; omega)]
  refine (Rx_le _ _ _ (by rw [length_eW]; omega)).trans ?_
  rw [length_eW]
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
  unfold Af; omega

theorem u_setD (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hX : X.length = n * (N * K)) :
    exactTime setD (sT3 n N K W j neg X) ≤ 200 * (Af N K W j * (Lb n N K W j neg + 1)) := by
  have hm := (maxLen_sT (W := W) (j := j) (neg := neg) hN hK hn hX).2.2.2.1
  have e16 : sT3 n N K W j neg X 16 = bw (Nat.size N + 3) (dOf N W j neg) := by simp [sT3]
  have hd := dOf_lt (W := W) (j := j) (neg := neg) hN
  have hb : bitsVal (sT3 n N K W j neg X 16) = dOf N W j neg := by
    rw [e16]; exact bitsVal_bw (by have := two_mul_lt_size3 N; omega)
  have h := time_unary (sT3 n N K W j neg X) (src := 16) (dst := 36) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [sT3, sT2, sT1, stT, store0]) (by simp [sT3, sT2, sT1, stT, store0])
    (by simp [sT3, sT2, sT1, stT, store0]) (by simp [sT3, sT2, sT1, stT, store0])
    hm (by rw [hb]; unfold Lb; omega)
  rw [hb, e16, length_bw] at h
  refine h.trans ?_
  have a2 : N ≤ N * N * K := by
    calc N ≤ N * N := Nat.le_mul_of_pos_left _ hN
      _ ≤ N * N * K := Nat.le_mul_of_pos_right _ hK
  have := size_le' N
  have hA : N * N * K + 1 ≤ Af N K W j := by unfold Af; omega
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem u_setZ (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hX : X.length = n * (N * K)) :
    exactTime setZ (sT4 n N K W j neg X) ≤ 200 * (Af N K W j * (Lb n N K W j neg + 1)) := by
  have hm := (maxLen_sT (W := W) (j := j) (neg := neg) hN hK hn hX).2.2.2.2.1
  have hNK : N * K ≤ n * (N * K) := Nat.le_mul_of_pos_left _ hn
  have h := time_setZ (sT4 n N K W j neg X) (N := N) (K := K) (by simp [sT4, sT3, sT2, sT1])
    (by simp [sT4, sT3, sT2, sT1]) (by simp [sT4, sT3, sT2, sT1, stT, store0])
    (by simp [sT4, sT3, sT2, sT1, stT, store0]) hm (by unfold Lb; omega)
  refine h.trans ?_
  generalize Lb n N K W j neg = L
  have a1 : N * K ≤ N * N * K := by
    rw [show N * N * K = N * (N * K) by ring]; exact Nat.le_mul_of_pos_left _ hN
  have a2 : N ≤ N * K := Nat.le_mul_of_pos_right _ hK
  have hA : N * N * K + 1 ≤ Af N K W j := by unfold Af; omega
  have e1 : N * (4 * L + 10 + K * (4 * L + 9)) ≤ 10 * (N * (L + 1)) + 9 * (N * K * (L + 1)) := by
    have : N * (4 * L + 10 + K * (4 * L + 9)) = N * (4 * L + 10) + N * K * (4 * L + 9) := by ring
    rw [this]
    have b1 : N * (4 * L + 10) ≤ 10 * (N * (L + 1)) := by nlinarith
    have b2 : N * K * (4 * L + 9) ≤ 9 * (N * K * (L + 1)) := by nlinarith
    omega
  have c1 := Nat.mul_le_mul_right (L + 1) (show N ≤ Af N K W j by omega)
  have c2 := Nat.mul_le_mul_right (L + 1) (show N * K ≤ Af N K W j by omega)
  have c3 := Nat.mul_le_mul_right (L + 1) (show 1 ≤ Af N K W j by omega)
  rw [Nat.one_mul] at c3
  omega

theorem u_setM (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hX : X.length = n * (N * K)) :
    exactTime setM (sT5 n N K W j neg X) ≤ 200 * (Lb n N K W j neg + 1) :=
  (u_lf setM (by simp [setM, LoopFree]) rfl (k := 2) rfl
    (maxLen_sT (W := W) (j := j) (neg := neg) hN hK hn hX).2.2.2.2.2.1).trans
    (Nat.mul_le_mul_right _ (by norm_num))

theorem u_setK (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hX : X.length = n * (N * K)) :
    exactTime setK (sT6 n N K W j neg X) ≤ 1000 * (Lb n N K W j neg + 1) :=
  (u_lf setK (by simp [setK, seqs, setZero, LoopFree]) rfl (k := 14) rfl
    (maxLen_sT (W := W) (j := j) (neg := neg) hN hK hn hX).2.2.2.2.2.2.1).trans
    (Nat.mul_le_mul_right _ (by norm_num))

theorem u_fin (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hX : X.length = n * (N * K)) :
    exactTime fin (sT8 n N K W j neg X) ≤ 6000 * (Lb n N K W j neg + 1) :=
  (u_lf fin (by simp [fin, clr7, seqs, LoopFree]) rfl (k := 53) rfl
    (maxLen_sT (W := W) (j := j) (neg := neg) hN hK hn hX).2.2.2.2.2.2.2.2).trans
    (Nat.mul_le_mul_right _ (by norm_num))

theorem cnt_nloop7 (M : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n)
    (hX : X.length = n * (N * K)) :
    cnt M (cloop 11 10 body) (sT7 n N K W j neg X) =
      2 * M + 3 + (1 + n * (2 * M + 4 + Rb M N K (Nat.size N + 2) (eW W j neg).length)) :=
  cnt_nloop M _ (inv_sT7 hN) hn hK (by rw [← List.length_pos_iff, length_eW]; omega) hX
    (by simp [sT7, sT6, sT5, sT4, sT3, sT2, sT1, stT])
    (by simp [sT7, sT6, sT5, sT4, sT3, sT2, sT1, stT, store0]) (by simp [sT7, sT6, sT5])
    (by simp [sT7, sT6, sT5, hX])

theorem u_nloop (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hX : X.length = n * (N * K)) :
    exactTime (cloop 11 10 body) (sT7 n N K W j neg X) ≤
      5020 * (n * (Af N K W j * (Lb n N K W j neg + 1))) := by
  have hm := (maxLen_sT (W := W) (j := j) (neg := neg) hN hK hn hX).2.2.2.2.2.2.2.1
  refine (eT_noGrow _ (by decide) hm).trans ?_
  rw [cnt_nloop7 _ hN hK hn hX]
  have r := Rb_le (Lb n N K W j neg) N K (Nat.size N + 2) (eW W j neg).length hN hK
    (by rw [length_eW]; omega)
  rw [length_eW] at r ⊢
  generalize Rb (Lb n N K W j neg) N K (Nat.size N + 2) (Nat.size W + Nat.size j + 1) = R at r ⊢
  have hA : 1 ≤ Af N K W j := by unfold Af; omega
  change R ≤ 5000 * (Af N K W j * (Lb n N K W j neg + 1)) at r
  generalize Lb n N K W j neg = L at r ⊢
  generalize Af N K W j = A at r hA ⊢
  have c1 : L + 1 ≤ A * (L + 1) := Nat.le_mul_of_pos_left _ hA
  have c2 : A * (L + 1) ≤ n * (A * (L + 1)) := Nat.le_mul_of_pos_left _ hn
  have c3 : n * (2 * L + 4 + R) ≤ n * (10 * (A * (L + 1)) + 5000 * (A * (L + 1))) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : n * (10 * (A * (L + 1)) + 5000 * (A * (L + 1))) = 5010 * (n * (A * (L + 1))) := by ring
  omega

/-- **The main branch, upper bound.** -/
theorem exactTime_main_le (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hX : X.length = n * (N * K)) :
    exactTime prog (store0 n N K W j neg X) ≤
      20000 * (n * (Af N K W j * (Lb n N K W j neg + 1))) := by
  rw [eT_prog_main hN hK, eT_pK1 hN hX]
  have h1 := u_setUn (W := W) (j := j) (neg := neg) hn hX
  have h2 := u_setQ (W := W) (j := j) (neg := neg) hn hX
  have h3 := u_setE (W := W) (j := j) (neg := neg) hn hX
  have h4 := u_setU (W := W) (j := j) (neg := neg) hN hK hn hX
  have h5 := u_setG (W := W) (j := j) (neg := neg) hN hK hn hX
  have h6 := u_expo (W := W) (j := j) (neg := neg) hN hK hn hX
  have h7 := u_setD (W := W) (j := j) (neg := neg) hN hK hn hX
  have h8 := u_setZ (W := W) (j := j) (neg := neg) hN hK hn hX
  have h9 := u_setM (W := W) (j := j) (neg := neg) hN hK hn hX
  have h10 := u_setK (W := W) (j := j) (neg := neg) hN hK hn hX
  have h11 := u_nloop (W := W) (j := j) (neg := neg) hN hK hn hX
  have h12 := u_fin (W := W) (j := j) (neg := neg) hN hK hn hX
  have hA : 1 ≤ Af N K W j := by unfold Af; omega
  have hE : (Nat.size W + Nat.size j + 1) ≤ Af N K W j := by
    unfold Af; nlinarith [Nat.zero_le (N * N * K)]
  have c0 := Nat.mul_le_mul_right (Lb n N K W j neg + 1) hE
  generalize Lb n N K W j neg = L at *
  generalize Af N K W j = A at *
  have c1 : L + 1 ≤ A * (L + 1) := Nat.le_mul_of_pos_left _ hA
  have c2 : A * (L + 1) ≤ n * (A * (L + 1)) := Nat.le_mul_of_pos_left _ hn
  have c3 : n * (L + 1) ≤ n * (A * (L + 1)) := Nat.mul_le_mul_left _ c1
  omega

end Upper

section Lower

variable {n N K W j neg : ℕ} {X : List Bool}

theorem l_nloop (c : Fin 59) (hc : (cloop 11 10 body).preservesB c = true) (hN : 1 ≤ N)
    (hK : 1 ≤ K) (hn : 1 ≤ n) (hX : X.length = n * (N * K)) :
    n * (Af N K W j * (sT7 n N K W j neg X c).length) ≤
      3 * exactTime (cloop 11 10 body) (sT7 n N K W j neg X) := by
  have h1 := cnt_le_exactTime _ _ (maxGe_of_preserves (cloop 11 10 body)
    (coinFree_of_noGrow (by decide)) (preserves_of_preservesB hc) (sT7 n N K W j neg X))
  rw [cnt_nloop7 _ hN hK hn hX, length_eW] at h1
  have h2 := Rb_ge (sT7 n N K W j neg X c).length N K (Nat.size N + 2) (Nat.size W + Nat.size j + 1)
  change Af N K W j * _ ≤ _ at h2
  have h3 := Nat.mul_le_mul_left n h2
  have h4 : n * Rb (sT7 n N K W j neg X c).length N K (Nat.size N + 2) (Nat.size W + Nat.size j + 1)
      ≤ n * (2 * (sT7 n N K W j neg X c).length + 4 + Rb (sT7 n N K W j neg X c).length N K
        (Nat.size N + 2) (Nat.size W + Nat.size j + 1)) := Nat.mul_le_mul_left n (by omega)
  have e : n * (3 * Rb (sT7 n N K W j neg X c).length N K (Nat.size N + 2)
      (Nat.size W + Nat.size j + 1)) = 3 * (n * Rb (sT7 n N K W j neg X c).length N K
        (Nat.size N + 2) (Nat.size W + Nat.size j + 1)) := by ring
  omega

/-- **The main branch, lower bound.** -/
theorem le_exactTime_main (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hX : X.length = n * (N * K)) :
    n * (Af N K W j * (n * (N * K) + n + Nat.size n + Nat.size N + Nat.size K + Nat.size W +
      Nat.size j + Nat.size neg)) ≤ 24 * exactTime prog (store0 n N K W j neg X) := by
  have hT : exactTime (cloop 11 10 body) (sT7 n N K W j neg X) ≤
      exactTime prog (store0 n N K W j neg X) := by
    rw [eT_prog_main hN hK, eT_pK1 hN hX]; omega
  have l6 := l_nloop (W := W) (j := j) (neg := neg) 6 (by decide) hN hK hn hX
  have l10 := l_nloop (W := W) (j := j) (neg := neg) 10 (by decide) hN hK hn hX
  have l0 := l_nloop (W := W) (j := j) (neg := neg) 0 (by decide) hN hK hn hX
  have l1 := l_nloop (W := W) (j := j) (neg := neg) 1 (by decide) hN hK hn hX
  have l2 := l_nloop (W := W) (j := j) (neg := neg) 2 (by decide) hN hK hn hX
  have l3 := l_nloop (W := W) (j := j) (neg := neg) 3 (by decide) hN hK hn hX
  have l4 := l_nloop (W := W) (j := j) (neg := neg) 4 (by decide) hN hK hn hX
  have l5 := l_nloop (W := W) (j := j) (neg := neg) 5 (by decide) hN hK hn hX
  have c6 : (sT7 n N K W j neg X 6).length = n * (N * K) := by
    simp [sT7, sT6, sT5, sT4, sT3, sT2, sT1, stT, store0, hX]
  have c10 : (sT7 n N K W j neg X 10).length = n := by
    simp [sT7, sT6, sT5, sT4, sT3, sT2, sT1, stT, store0]
  have c0 : (sT7 n N K W j neg X 0).length = Nat.size n := by
    simp [sT7, sT6, sT5, sT4, sT3, sT2, sT1, stT, store0]
  have c1 : (sT7 n N K W j neg X 1).length = Nat.size N := by
    simp [sT7, sT6, sT5, sT4, sT3, sT2, sT1, stT, store0]
  have c2 : (sT7 n N K W j neg X 2).length = Nat.size K := by
    simp [sT7, sT6, sT5, sT4, sT3, sT2, sT1, stT, store0]
  have c3 : (sT7 n N K W j neg X 3).length = Nat.size W := by
    simp [sT7, sT6, sT5, sT4, sT3, sT2, sT1, stT, store0]
  have c4 : (sT7 n N K W j neg X 4).length = Nat.size j := by
    simp [sT7, sT6, sT5, sT4, sT3, sT2, sT1, stT, store0]
  have c5 : (sT7 n N K W j neg X 5).length = Nat.size neg := by
    simp [sT7, sT6, sT5, sT4, sT3, sT2, sT1, stT, store0]
  rw [c6] at l6; rw [c10] at l10; rw [c0] at l0; rw [c1] at l1; rw [c2] at l2; rw [c3] at l3
  rw [c4] at l4; rw [c5] at l5
  have e : n * (Af N K W j * (n * (N * K) + n + Nat.size n + Nat.size N + Nat.size K + Nat.size W +
      Nat.size j + Nat.size neg)) = n * (Af N K W j * (n * (N * K))) + n * (Af N K W j * n) +
      n * (Af N K W j * Nat.size n) + n * (Af N K W j * Nat.size N) +
      n * (Af N K W j * Nat.size K) + n * (Af N K W j * Nat.size W) +
      n * (Af N K W j * Nat.size j) + n * (Af N K W j * Nat.size neg) := by ring
  omega

end Lower

end AutTM

end SigabaNeo.Circuit.RingOps
