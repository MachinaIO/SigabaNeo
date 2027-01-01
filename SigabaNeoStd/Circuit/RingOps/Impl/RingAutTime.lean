import SigabaNeoStd.Circuit.RingOps.Impl.RingAutRun
import SigabaNeoStd.Machines.ComponentMachine.Automorphism.Time

/-!
# `Aut` on column primitives: the charged steps of one element

`cnt M body` on the stores of the element loop is the closed form `Rb` (`cnt_body`).
-/

namespace SigabaNeo.Circuit.RingOps

namespace AutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic SigabaNeo.ComponentMachines.Automorphism

/-- One round of square-and-multiply. -/
def Re (M w : ℕ) : ℕ := 6 * (2 * M + 3) + 1 + 2 * (3 * (2 * M + 3) + 1 + (w + 1) * (28 * M + 46))

/-- Square-and-multiply over `e` bits. -/
def Rx (M w e : ℕ) : ℕ := 3 * (2 * M + 3) + 1 + e * (2 * M + 4 + Re M w)

theorem cnt_expBody (M : ℕ) (s : Tape.Store 59) {w : ℕ} (h16 : (s 16).length = w + 1)
    (h14 : (s 14).length = w + 1) : cnt M expBody s = Re M w := by
  have hp : ∀ t : Tape.Store 59, (run (mulModN 18 16 17 12 20 21) t) 14 = t 14 := fun t =>
    run_eq_of_preserves (mulModN 18 16 17 12 20 21) rfl (preserves_of_preservesB (by decide)) t
  simp only [expBody, seqs, cnt, run_seq, run_copy, Prim.pad]
  rw [cnt_mulModN M (by decide) (by decide), cnt_mulModN M (by decide) (by decide)]
  simp only [ite_self, Function.update_of_ne (show (14 : Fin 59) ≠ 16 by decide), hp,
    Function.update_of_ne (show (14 : Fin 59) ≠ 17 by decide), Nat.add_zero, Function.update_self]
  have e1 : s 16 ≠ [] := fun h => by rw [h] at h16; simp at h16
  have e2 : s 14 ≠ [] := fun h => by rw [h] at h14; simp at h14
  rw [h16, h14, if_neg e1, if_neg e2, Re]
  ring

theorem cnt_expo (M : ℕ) (t : Tape.Store 59) {w Q G : ℕ} {E : List Bool} (hQ : Q < 2 ^ w)
    (hQ2 : 2 ≤ Q) (hG : G < Q) (h12 : t 12 = bw (w + 1) Q) (h13 : t 13 = bw (w + 1) 1)
    (h14 : t 14 = bw (w + 1) G) (h15 : t 15 = E) (h17 : t 17 = []) (h18 : t 18 = [])
    (h19 : t 19 = []) (h20 : t 20 = []) (h21 : t 21 = []) (h23 : t 23 = []) (hE : E ≠ []) :
    cnt M expo t = Rx M w E.length := by
  have h1Q : 1 % Q = 1 := Nat.mod_eq_of_lt (by omega)
  have h0 : run (seq (prim (.copy 16 13)) (prim (.copy 22 15))) t = expG t w Q G E 0 := by
    simp only [run_seq, run_copy, expG, List.take_zero, List.drop_zero, bitsVal_nil, pow_zero,
      h1Q, Function.update_of_ne (show (15 : Fin 59) ≠ 16 by decide), h13, h15]
  have e : cnt M expo t = 2 * (2 * M + 3) + (2 * M + 3 + cnt M (.loop 23 expBody)
      (Function.update (expG t w Q G E 0) 23 ((expG t w Q G E 0) 15))) := by
    rw [← h0]
    simp only [expo, seqs, cloop, cnt, Prim.pad, run_seq, run_copy, Nat.add_zero]
    ring
  have h15' : (expG t w Q G E 0) 15 = E := by simp [expG, h15]
  rw [e, h15', cnt_stage M 23 expBody (expG t w Q G E) E (Re M w)
    (fun j hj u => expo_step t hQ hQ2 hG h12 h14 h17 h18 h19 h20 h21 j hj u)
    (fun j hj u => cnt_expBody M _ (by simp [expG]) (by simp [expG, h14])), if_neg hE, Rx]
  ring

theorem cnt_maddB' (M : ℕ) (t : Tape.Store 59) : cnt M (maddB 51 52 53 54 55) t = 12 * M + 19 := by
  simp only [maddB, maddRest, add, push, sin, cnt, Prim.pad, ite_self]; ring

theorem cnt_canonB' (M : ℕ) (t : Tape.Store 59) : cnt M (canonB 51 53 56) t = 6 * M + 10 := by
  simp only [canonB, add, setZero, cnt, Prim.pad, ite_self]; ring

/-- `X^{−d}` once. -/
def Rd (M K N : ℕ) : ℕ :=
  2 * M + 3 + (2 * M + 4 + 2 * N * (2 * M + 4 + (2 * M + 4 + K * (4 * M + 8) + (2 * M + 4))))

/-- One Horner round. -/
def Rh (M K N : ℕ) : ℕ :=
  3 * (2 * M + 3) + cElem M K N (12 * M + 19) + (2 * M + 4 + K * (4 * M + 8)) + Rd M K N

theorem pres30 {p : Prog 59} (hp : p.preservesB 30 = true) (hc : p.CoinFree) (t : Tape.Store 59) :
    (run p t) 30 = t 30 := run_eq_of_preserves p hc (preserves_of_preservesB hp) t

theorem cnt_rotE (M : ℕ) (t : Tape.Store 59) {K N : ℕ} (hK : 0 < K) (hN : 0 < N)
    (h30 : (t 30).length = K) (h32 : (t 32).length = 2 * N) : cnt M rotE t = Rd M K N := by
  rw [rotE, cnt_rotD M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) t
    (by omega) (by omega), h30, h32, Rd]

theorem cnt_hStepP (M : ℕ) (t : Tape.Store 59) {K N : ℕ} (hK : 0 < K) (hN : 0 < N)
    (h30 : (t 30).length = K) (h31 : (t 31).length = N) (h32 : (t 32).length = 2 * N) :
    cnt M hStepP t = Rh M K N := by
  have hp30 : ∀ u : Tape.Store 59,
      (run (elemLoop 48 31 49 30 42 43 51 52 53 50 (maddB 51 52 53 54 55)) u) 30 = u 30 :=
    pres30 (by decide) rfl
  have hp32 : ∀ u : Tape.Store 59,
      (run (elemLoop 48 31 49 30 42 43 51 52 53 50 (maddB 51 52 53 54 55)) u) 32 = u 32 :=
    fun u => run_eq_of_preserves (elemLoop 48 31 49 30 42 43 51 52 53 50 (maddB 51 52 53 54 55))
      rfl (preserves_of_preservesB (by decide)) u
  have hq30 : ∀ u : Tape.Store 59, (run (rotB 49 30 41) u) 30 = u 30 := pres30 (by decide) rfl
  have hq32 : ∀ u : Tape.Store 59, (run (rotB 49 30 41) u) 32 = u 32 :=
    fun u => run_eq_of_preserves (rotB 49 30 41) rfl (preserves_of_preservesB (by decide)) u
  simp only [hStepP, seqs, cnt, Prim.pad, Nat.add_zero, run_prim, Prim.apply]
  rw [cnt_elemLoop M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (preserves_of_preservesB (by decide))
    (show (maddB 51 52 53 54 55 : Prog 59).CoinFree from rfl) _ (by simpa using h30) hK
    (by simpa using h31) hN (fun u _ => cnt_maddB' M u)]
  rw [cnt_rotB M 49 30 41 _ (by simp [hp30, h30]; omega), cnt_rotE M _ hK hN
    (by simp [hq30, hp30, h30]) (by simp [hq32, hp32, h32])]
  simp only [Function.update_of_ne (show (30 : Fin 59) ≠ 43 by decide), hp30, h30, Rh]
  ring

/-- A loop over `Uq` whose body keeps `Wk`, `Uq`, `V2` and costs `R` given their lengths. -/
theorem cnt_cloop46 (M : ℕ) (body : Prog 59) (h30 : body.preservesB 30 = true)
    (h31 : body.preservesB 31 = true) (h32 : body.preservesB 32 = true) (hc : body.CoinFree)
    {K N R : ℕ} (hN : 0 < N)
    (hR : ∀ t : Tape.Store 59, (t 30).length = K → (t 31).length = N → (t 32).length = 2 * N →
      cnt M body t = R) (s : Tape.Store 59) (hs30 : (s 30).length = K) (hs31 : (s 31).length = N)
    (hs32 : (s 32).length = 2 * N) :
    cnt M (cloop 46 31 body) s = 2 * M + 4 + N * (2 * M + 4 + R) := by
  have hQ : ∀ t : Tape.Store 59, ((t 30).length = K ∧ (t 31).length = N ∧
      (t 32).length = 2 * N) → ((roundStep 46 body t) 30).length = K ∧
        ((roundStep 46 body t) 31).length = N ∧ ((roundStep 46 body t) 32).length = 2 * N := by
    intro t ht
    simp only [roundStep]
    rw [run_eq_of_preserves body hc (preserves_of_preservesB h30),
      run_eq_of_preserves body hc (preserves_of_preservesB h31),
      run_eq_of_preserves body hc (preserves_of_preservesB h32)]
    simpa [tailAt] using ht
  have := cnt_cloop_pos M 46 31 body (fun t => (t 30).length = K ∧ (t 31).length = N ∧
      (t 32).length = 2 * N) R hQ (fun t ht => hR _ (by simpa [tailAt] using ht.1)
        (by simpa [tailAt] using ht.2.1) (by simpa [tailAt] using ht.2.2)) s
      (by simp [hs30, hs31, hs32]) (by omega)
  rw [this, hs31]

/-- **One element.** -/
def Rb (M N K w e : ℕ) : ℕ :=
  Rx M w e + (2 * M + 4 + N * K * (6 * M + 12)) + (2 * M + 4 + N * (2 * M + 4 + Rh M K N)) +
    (2 * M + 4 + N * (2 * M + 4 + Rd M K N)) + cElem M K N (6 * M + 10) +
    (2 * M + 4 + N * K * (12 * M + 21)) + (2 * M + 3)

theorem cnt_body (M : ℕ) (S : Tape.Store 59) {N K G d : ℕ} {E xs y : List Bool}
    (h : Inv S N K G d E) (hK : 0 < K) (hE : E ≠ []) (hxs : N * K ≤ xs.length)
    (hy : N * K ≤ y.length) (h40 : S 40 = xs) (h44 : S 44 = y) :
    cnt M body S = Rb M N K (Nat.size N + 2) E.length := by
  obtain ⟨hN, hG, hd, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h30, h31, h32,
    h36, h37, h38, h39, h41, h42, h43, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55,
    h56⟩ := h
  have hdQ : d ≤ 2 * N := by
    rw [hd]; exact (Nat.mod_lt _ (by omega)).le
  have hQ : 2 * N < 2 ^ (Nat.size N + 2) := by
    have := two_mul_lt_size N; rw [pow_succ] at this ⊢; omega
  have hNK : 0 < N * K := Nat.mul_pos hN hK
  have r1 : run expo S = S := by
    rw [run_expo S (w := Nat.size N + 2) hQ (by omega) hG h12 h13 h14 h15 h17 h18 h19 h20 h21 h22
      h23, ← hd, ← h16, Function.update_eq_self]
  set a := xs.take (N * K) with ha_def
  have ha : a.length = N * K := by simp [a]; omega
  set S1 := Function.update (Function.update S 41 a) 40 (rot (N * K) xs) with hS1
  have r2 : run (loadG 49 37 41 40) S = S1 := by
    rw [run_loadG (by decide) (by decide) (by decide) S h49 (by simp [h37, h41])
      (by simp [h37, h40, hxs])]
    simp [h37, h41, h40, S1, a]
  have r3 := run_horner S1 (d := d) (a := a) hN (by simp [S1, h30]) (by simp [S1, h31])
    (by simp [S1, h32]) (by simp [S1, h36]) hdQ (by simp [S1, h38]) (by simp [S1, h39])
    (by simp [S1]) ha (by simp [S1, h42]) (by simp [S1, h43]) (by simp [S1, h45])
    (by simp [S1, h46]) (by simp [S1, h47]) (by simp [S1, h48]) (by simp [S1, h49])
    (by simp [S1, h50]) (by simp [S1, h51]) (by simp [S1, h52]) (by simp [S1, h53])
    (by simp [S1, h54]) (by simp [S1, h55])
  have hlh := length_hW (K := K) hN d a N
  have r4 := run_post (Function.update S1 42 (hW N K d a N)) (d := d) (h := hW N K d a N) hN
    (by simp [S1, h30]) (by simp [S1, h31]) (by simp [S1, h32]) (by simp [S1, h36]) hdQ
    (by simp [S1, h39]) (by simp) hlh (by simp [S1, h45]) (by simp [S1, h46]) (by simp [S1, h47])
    (by simp [S1, h49])
  rw [Function.update_idem] at r4
  have hlA : (autW N K d a).length = N * K := length_autW hN d a
  have r5 := run_canonPass (Function.update S1 42 (autW N K d a)) (v := autW N K d a) hN
    (by simp [S1, h30]) (by simp [S1, h31]) (by simp [S1, h39]) (by simp) hlA
    (by simp [S1, h48]) (by simp [S1, h49]) (by simp [S1, h50]) (by simp [S1, h51])
    (by simp [S1, h52]) (by simp [S1, h53]) (by simp [S1, h56])
  rw [Function.update_idem] at r5
  have hautW : ((rotW K)^[d])^[N] (hW N K d a N) = autW N K d a := rfl
  have e : cnt M body S = cnt M expo S + cnt M (loadG 49 37 41 40) (run expo S) +
      cnt M (cloop 46 31 hStepP) (run (loadG 49 37 41 40) (run expo S)) +
      cnt M (cloop 46 31 rotE) (run (cloop 46 31 hStepP) (run (loadG 49 37 41 40) (run expo S))) +
      cnt M (elemLoop 48 31 49 30 42 39 51 52 53 50 (canonB 51 53 56)) (run (cloop 46 31 rotE)
        (run (cloop 46 31 hStepP) (run (loadG 49 37 41 40) (run expo S)))) +
      cnt M (swapG 49 37 44 42 50) (run (elemLoop 48 31 49 30 42 39 51 52 53 50 (canonB 51 53 56))
        (run (cloop 46 31 rotE) (run (cloop 46 31 hStepP) (run (loadG 49 37 41 40)
          (run expo S))))) + (2 * M + 3) := by
    simp only [body, seqs, cnt, Prim.pad, Nat.add_zero]; ring
  rw [e, r1, r2, r3, r4, hautW, r5]
  rw [cnt_expo M S (w := Nat.size N + 2) hQ (by omega) hG h12 h13 h14 h15 h17 h18 h19 h20 h21 h23
    hE]
  rw [cnt_loadG M 49 37 41 40 S (by simp [h37]; omega), h37, List.length_replicate]
  rw [cnt_cloop46 M hStepP (by decide) (by decide) (by decide) rfl hN
    (fun t a b c => cnt_hStepP M t hK hN a b c) S1 (by simp [S1, h30]) (by simp [S1, h31])
    (by simp [S1, h32])]
  rw [cnt_cloop46 M rotE (by decide) (by decide) (by decide) rfl hN
    (fun t a _ c => cnt_rotE M t hK hN a c) _ (by simp [S1, h30]) (by simp [S1, h31])
    (by simp [S1, h32])]
  rw [cnt_elemLoop M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (preserves_of_preservesB (by decide))
    (show (canonB 51 53 56 : Prog 59).CoinFree from rfl) _ (by simp [S1, h30]) hK
    (by simp [S1, h31]) hN (fun u _ => cnt_canonB' M u)]
  rw [cnt_swapG M 49 37 44 42 50 _ (by simp [S1, h37]; omega)]
  simp only [S1, Function.update_apply, show (37 : Fin 59) ≠ 42 by decide,
    show (37 : Fin 59) ≠ 40 by decide, show (37 : Fin 59) ≠ 41 by decide, ite_false, h37,
    List.length_replicate, Rb]

/-- **The element loop.** -/
theorem cnt_nloop (M : ℕ) (S : Tape.Store 59) {n N K G d : ℕ} {E X : List Bool}
    (h : Inv S N K G d E) (hn : 0 < n) (hK : 0 < K) (hE : E ≠ [])
    (hX : X.length = n * (N * K)) (h10 : S 10 = rep n) (h11 : S 11 = []) (h40 : S 40 = X)
    (h44 : S 44 = rep (n * (N * K)) false) :
    cnt M (cloop 11 10 body) S =
      2 * M + 3 + (1 + n * (2 * M + 4 + Rb M N K (Nat.size N + 2) E.length)) := by
  have e : cnt M (cloop 11 10 body) S = 2 * M + 3 + cnt M (.loop 11 body)
      (Function.update (nlG S n N K d X 0) 11 (rep n)) := by
    rw [nlG_zero S h40 h44, ← h10]
    simp only [cloop, cnt, Prim.pad, run_copy, Nat.add_zero]
    rfl
  have hNK : N * K ≤ n * (N * K) := Nat.le_mul_of_pos_left _ hn
  rw [e, cnt_stage M 11 body (nlG S n N K d X) (rep n) (Rb M N K (Nat.size N + 2) E.length)
    (fun r hr w => nloop_step S h hX r (by simpa using hr) w)
    (fun r hr w => cnt_body M _ (Inv_nlG h r w) hK hE (xs := rot (r * (N * K)) X)
      (y := rep ((n - r) * (N * K)) false ++ resL N K d X r)
      (by
        rw [List.length_replicate] at hr
        rw [length_rot _ _ (by rw [hX]; exact Nat.mul_le_mul_right _ hr.le), hX]; exact hNK)
      (by
        simp only [List.length_append, List.length_replicate, length_resL]
        rw [List.length_replicate] at hr
        rw [← Nat.add_mul, Nat.sub_add_cancel hr.le]; exact hNK)
      (by simp [nlG]) (by simp [nlG]))]
  rw [if_neg (by simp; omega), List.length_replicate]

theorem Rb_ge (M N K w e : ℕ) : (e * (w + 1) + N * N * K + 1) * M ≤ 3 * Rb M N K w e := by
  have h1 : e * (w + 1) * M ≤ Rx M w e := by
    have h : (w + 1) * M ≤ 2 * M + 4 + Re M w := by unfold Re; nlinarith
    have := Nat.mul_le_mul_left e h
    rw [← Nat.mul_assoc] at this
    unfold Rx; omega
  have h2 : N * N * K * M ≤ 2 * M + 4 + N * (2 * M + 4 + Rh M K N) := by
    have e1 : K * M ≤ cBody M K (12 * M + 19) := by unfold cBody; nlinarith
    have e2 : N * (K * M) ≤ cElem M K N (12 * M + 19) := by
      have := Nat.mul_le_mul_left N e1; unfold cElem; nlinarith
    have e3 : N * K * M ≤ 2 * M + 4 + Rh M K N := by
      rw [Nat.mul_assoc]; unfold Rh; omega
    have := Nat.mul_le_mul_left N e3
    rw [show N * (N * K * M) = N * N * K * M by ring] at this
    omega
  have h4 : Rx M w e + (2 * M + 4 + N * (2 * M + 4 + Rh M K N)) + (2 * M + 3) ≤
      Rb M N K w e := by unfold Rb; omega
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

theorem Re_le (M w : ℕ) : Re M w ≤ 200 * ((w + 1) * (M + 1)) := by
  unfold Re; nlinarith [Nat.zero_le (w * M)]

theorem Rx_le (M w e : ℕ) (he : 1 ≤ e) : Rx M w e ≤ 300 * (e * (w + 1) * (M + 1)) := by
  have h1 := Re_le M w
  have hA : M + 1 ≤ (w + 1) * (M + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : 2 * M + 4 + Re M w ≤ 210 * ((w + 1) * (M + 1)) := by omega
  have h3 := Nat.mul_le_mul_left e h2
  have h4 : (w + 1) * (M + 1) ≤ e * ((w + 1) * (M + 1)) := Nat.le_mul_of_pos_left _ he
  have e1 : e * (210 * ((w + 1) * (M + 1))) = 210 * (e * (w + 1) * (M + 1)) := by ring
  have e2 : e * ((w + 1) * (M + 1)) = e * (w + 1) * (M + 1) := by ring
  unfold Rx; omega

theorem Rd_le (M K N : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) : Rd M K N ≤ 100 * (N * K * (M + 1)) := by
  have h1 : 1 ≤ N * K := Nat.mul_pos hN hK
  have h2 : M + 1 ≤ N * K * (M + 1) := Nat.le_mul_of_pos_left _ h1
  have h3 : 6 * M + 12 + K * (4 * M + 8) ≤ 20 * (K * (M + 1)) := by nlinarith
  have h4 := Nat.mul_le_mul_left (2 * N) h3
  have e1 : 2 * N * (20 * (K * (M + 1))) = 40 * (N * K * (M + 1)) := by ring
  have h5 : N ≤ N * K * (M + 1) := by nlinarith
  have e2 : 2 * N * (2 * M + 4 + (2 * M + 4 + K * (4 * M + 8) + (2 * M + 4))) =
      2 * N * (6 * M + 12 + K * (4 * M + 8)) := by ring
  unfold Rd; omega

theorem cElem_le (M K N R : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) (hR : R ≤ 12 * M + 19) :
    cElem M K N R ≤ 300 * (N * K * (M + 1)) := by
  have h1 : 1 ≤ N * K := Nat.mul_pos hN hK
  have h2 : M + 1 ≤ N * K * (M + 1) := Nat.le_mul_of_pos_left _ h1
  have h3 : cBody M K R ≤ 100 * (K * (M + 1)) := by
    have : M + 1 ≤ K * (M + 1) := Nat.le_mul_of_pos_left _ hK
    unfold cBody; nlinarith
  have h4 : 2 * M + 4 + cBody M K R ≤ 110 * (K * (M + 1)) := by
    have : M + 1 ≤ K * (M + 1) := Nat.le_mul_of_pos_left _ hK
    omega
  have h5 := Nat.mul_le_mul_left N h4
  have e1 : N * (110 * (K * (M + 1))) = 110 * (N * K * (M + 1)) := by ring
  have h6 : K * (12 * M + 21) ≤ 21 * (K * (M + 1)) := by nlinarith
  have h7 : K * (M + 1) ≤ N * K * (M + 1) := Nat.mul_le_mul_right _ (by nlinarith)
  unfold cElem; omega

theorem Rh_le (M K N : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) : Rh M K N ≤ 1000 * (N * K * (M + 1)) := by
  have h1 : 1 ≤ N * K := Nat.mul_pos hN hK
  have h2 : M + 1 ≤ N * K * (M + 1) := Nat.le_mul_of_pos_left _ h1
  have h3 := cElem_le M K N (12 * M + 19) hN hK le_rfl
  have h4 := Rd_le M K N hN hK
  have h6 : K * (4 * M + 8) ≤ 8 * (K * (M + 1)) := by nlinarith
  have h7 : K * (M + 1) ≤ N * K * (M + 1) := Nat.mul_le_mul_right _ (by nlinarith)
  unfold Rh; omega

theorem mulN_le {N a b : ℕ} (h : a ≤ b) : N * a ≤ N * b := Nat.mul_le_mul_left N h

theorem Rb_le (M N K w e : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) (he : 1 ≤ e) :
    Rb M N K w e ≤ 5000 * ((e * (w + 1) + N * N * K + 1) * (M + 1)) := by
  have h1 : 1 ≤ N * K := Nat.mul_pos hN hK
  have h2 : M + 1 ≤ N * K * (M + 1) := Nat.le_mul_of_pos_left _ h1
  have h2' : N * K * (M + 1) ≤ N * N * K * (M + 1) := by
    rw [show N * N * K * (M + 1) = N * (N * K * (M + 1)) by ring]
    exact Nat.le_mul_of_pos_left _ hN
  have r1 := Rx_le M w e he
  have r5 := Rh_le M K N hN hK
  have r3 := Rd_le M K N hN hK
  have r4 := cElem_le M K N (6 * M + 10) hN hK (by omega)
  have r6 : N * (2 * M + 4 + Rh M K N) ≤ 1010 * (N * N * K * (M + 1)) := by
    have := mulN_le (N := N) (show 2 * M + 4 + Rh M K N ≤ 1010 * (N * K * (M + 1)) by omega)
    calc _ ≤ _ := this
      _ = _ := by ring
  have r7 : N * (2 * M + 4 + Rd M K N) ≤ 110 * (N * N * K * (M + 1)) := by
    have := mulN_le (N := N) (show 2 * M + 4 + Rd M K N ≤ 110 * (N * K * (M + 1)) by omega)
    calc _ ≤ _ := this
      _ = _ := by ring
  have r8 : N * K * (6 * M + 12) ≤ 12 * (N * K * (M + 1)) := by nlinarith
  have r9 : N * K * (12 * M + 21) ≤ 21 * (N * K * (M + 1)) := by nlinarith
  have hT : (e * (w + 1) + N * N * K + 1) * (M + 1) =
      e * (w + 1) * (M + 1) + N * N * K * (M + 1) + (M + 1) := by ring
  rw [hT]
  unfold Rb
  omega

end AutTM

end SigabaNeo.Circuit.RingOps
