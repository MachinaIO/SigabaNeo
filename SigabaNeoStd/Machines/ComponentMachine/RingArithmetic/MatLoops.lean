import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.RingLoops

/-!
# Loops of ring dot products

On the tapes of the ring block (`RingMac`), with words of `L = N K` cells per ring element, the
loops of a product `Z = X Yᵀ` of an `m × n` and a `p × n` matrix of ring elements:

* `iBody`: load the next ring element of the row `Xr` (`37`) into `A` (`24`) and the next ring
  element of `Ys` (`6`) into `Bw` (`25`), run `rmac` (`E := E + A · Bw`), clear `R`, `A`, `Bw`;
* `inner`: `n = |Un|` rounds of `iBody` (`Un` on `31`, counter `32`): `E := E + Σ_c Xr_c Ys_c`;
* `mBody`: swap the accumulator `E` (`23`) with the head of the queue `Zq` (`28`), then `inner`;
* `mid`: `p = |Up|` rounds of `mBody` (`Up` on `33`, counter `34`), one per row of `Y`;
* `oBody`: load the next row of `Xs` (`5`) into `Xr` (template `T8` on `8`, of `n L` cells), run
  `mid`, clear `Xr`;
* `outer`: `m = |Um|` rounds of `oBody` (`Um` on `35`, counter `36`), then a last swap: ring
  element `a p + b` of the queue becomes `q_{a p + b} + Σ_c X_{a c} Y_{b c}` (`run_outer`,
  `decW_mRes`).

The swaps and loads use the template `W2` (`26`, of `L` cells) and the counter `27`.
-/

namespace SigabaNeo.ComponentMachines.RingArithmetic.MatLoops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines.RingArithmetic

/-! ### The loops -/

/-- One round of the inner loop. -/
def iBody : Prog 40 :=
  seqs (loadG 27 26 24 37) [loadG 27 26 25 6, rmac, setZero 22, setZero 24, setZero 25]

/-- The inner loop. -/
def inner : Prog 40 := cloop 32 31 iBody

/-- One round of the middle loop. -/
def mBody : Prog 40 := .seq (swapG 27 26 28 23 18) inner

/-- The middle loop. -/
def mid : Prog 40 := cloop 34 33 mBody

/-- One round of the outer loop. -/
def oBody : Prog 40 := seqs (loadG 27 8 37 5) [mid, setZero 37]

/-- The outer loop and the last swap. -/
def outer : Prog 40 := .seq (cloop 36 35 oBody) (swapG 27 26 28 23 18)

/-- The tapes the loops leave alone, at their values, and the registers at rest. -/
structure MPre (K N : ℕ) (t : Store 40) : Prop where
  hK : 0 < K
  hN : 0 < N
  h10 : t 10 = []
  h18 : t 18 = []
  h19 : t 19 = []
  h21 : t 21 = []
  h27 : t 27 = []
  h11 : (t 11).length = K
  h20 : (t 20).length = N
  h12 : t 12 = wide K 0
  h13 : t 13 = wide K 0
  h14 : t 14 = wide K 0
  h15 : t 15 = topM K
  h16 : t 16 = lowM K
  h22 : t 22 = List.replicate K false
  h24 : t 24 = List.replicate (N * K) false
  h25 : t 25 = List.replicate (N * K) false
  h26 : (t 26).length = N * K

theorem MPre.congr {K N : ℕ} {t t' : Store 40} (h : MPre K N t)
    (e : ∀ i : Fin 40, i ≠ 5 → i ≠ 6 → i ≠ 23 → i ≠ 28 → i ≠ 32 → i ≠ 34 → i ≠ 36 → i ≠ 37 →
      t' i = t i) : MPre K N t' := by
  have f := fun (i : Fin 40) (h1 : i ≠ 5) (h2 : i ≠ 6) (h3 : i ≠ 23) (h4 : i ≠ 28) (h5 : i ≠ 32)
    (h6 : i ≠ 34) (h7 : i ≠ 36) (h8 : i ≠ 37) => e i h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨h.hK, h.hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h.h10
  · rw [f 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h.h18
  · rw [f 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h.h19
  · rw [f 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h.h21
  · rw [f 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h.h27
  · rw [f 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h.h11
  · rw [f 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h.h20
  · rw [f 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h.h12
  · rw [f 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h.h13
  · rw [f 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h.h14
  · rw [f 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h.h15
  · rw [f 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h.h16
  · rw [f 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h.h22
  · rw [f 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h.h24
  · rw [f 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h.h25
  · rw [f 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h.h26

theorem run_iBody {K N L : ℕ} (hL : N * K = L) {t : Store 40} (h : MPre K N t)
    (h23 : (t 23).length = L) (h37 : L ≤ (t 37).length) (h6 : L ≤ (t 6).length) :
    run iBody t = Function.update (Function.update (Function.update t
      37 (rot L (t 37))) 6 (rot L (t 6))) 23 (rmacW K N (t 23) ((t 37).take L) ((t 6).take L)) := by
  subst hL
  have hK := h.hK
  have hN := h.hN
  have d0 : (List.replicate (N * K) false).drop (N * K) = [] := by simp
  simp only [iBody, run_seqs_cons, run_seqs_nil]
  rw [run_loadG (by decide) (by decide) (by decide) t h.h27 (by rw [h.h26, h.h24]; simp)
    (by rw [h.h26]; exact h37), h.h26, h.h24, d0, List.nil_append]
  set t1 := Function.update (Function.update t 24 ((t 37).take (N * K))) 37 (rot (N * K) (t 37))
  have v1 : ∀ i : Fin 40, i ≠ 24 → i ≠ 37 → t1 i = t i := fun i a b => by simp [t1, a, b]
  rw [run_loadG (by decide) (by decide) (by decide) t1
    (by rw [v1 27 (by decide) (by decide), h.h27])
    (by rw [v1 26 (by decide) (by decide), v1 25 (by decide) (by decide), h.h26, h.h25]; simp)
    (by rw [v1 26 (by decide) (by decide), v1 6 (by decide) (by decide), h.h26]; exact h6),
    v1 26 (by decide) (by decide), v1 25 (by decide) (by decide), v1 6 (by decide) (by decide),
    h.h26, h.h25, d0, List.nil_append]
  set t2 := Function.update (Function.update t1 25 ((t 6).take (N * K))) 6 (rot (N * K) (t 6))
  have v2 : ∀ i : Fin 40, i ≠ 6 → i ≠ 24 → i ≠ 25 → i ≠ 37 → t2 i = t i := fun i a b c d => by
    simp [t2, a, c, v1 i b d]
  have hpre : RmacPre K N t2 := by
    refine ⟨hK, hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [v2 10 (by decide) (by decide) (by decide) (by decide), h.h10]
    · rw [v2 18 (by decide) (by decide) (by decide) (by decide), h.h18]
    · rw [v2 19 (by decide) (by decide) (by decide) (by decide), h.h19]
    · rw [v2 21 (by decide) (by decide) (by decide) (by decide), h.h21]
    · rw [v2 11 (by decide) (by decide) (by decide) (by decide), h.h11]
    · rw [v2 20 (by decide) (by decide) (by decide) (by decide), h.h20]
    · rw [v2 22 (by decide) (by decide) (by decide) (by decide), h.h22, List.length_replicate]
    · rw [v2 12 (by decide) (by decide) (by decide) (by decide), h.h12]
    · rw [v2 13 (by decide) (by decide) (by decide) (by decide), h.h13]
    · rw [v2 14 (by decide) (by decide) (by decide) (by decide), h.h14]
    · rw [v2 15 (by decide) (by decide) (by decide) (by decide), h.h15]
    · rw [v2 16 (by decide) (by decide) (by decide) (by decide), h.h16]
    · rw [v2 23 (by decide) (by decide) (by decide) (by decide), h23]
    · simp [t2, t1]; omega
    · simp [t2]; omega
  rw [run_rmac hpre]
  have e23 : t2 23 = t 23 := v2 23 (by decide) (by decide) (by decide) (by decide)
  have e24 : t2 24 = (t 37).take (N * K) := by simp [t2, t1]
  have e25 : t2 25 = (t 6).take (N * K) := by simp [t2]
  have hl : (rreg K (t2 25) (t2 22) N).length = K :=
    length_rreg (by rw [e25]; simp; omega) hpre.h22 N le_rfl
  have hl24 : ((t 37).take (N * K)).length = N * K := by simp; omega
  have hl25 : ((t 6).take (N * K)).length = N * K := by simp; omega
  have hl' : (rreg K ((t 6).take (N * K)) (List.replicate K false) N).length = K := by
    have := hl; rwa [e25, v2 22 (by decide) (by decide) (by decide) (by decide), h.h22] at this
  rw [e23, e24, e25]
  simp only [run_setZero]
  funext i
  fin_cases i <;> simp [t2, t1, h.h22, h.h24, h.h25, hl', hl24, hl25, rmacW]

/-- The accumulator of the inner loop after `j` rounds. -/
def iE (K N L : ℕ) (e X Y : List Bool) : ℕ → List Bool
  | 0 => e
  | j + 1 => rmacW K N (iE K N L e X Y j) (blkW L j X) (blkW L j Y)

theorem length_iE {K N L : ℕ} (hK : 0 < K) (hN : 0 < N) (hL : N * K = L) {e X Y : List Bool}
    (he : e.length = L) {J : ℕ} (hY : J * L ≤ Y.length) :
    ∀ j ≤ J, (iE K N L e X Y j).length = L
  | 0, _ => he
  | j + 1, hj => by
    rw [iE]
    have := length_rmacW hK hN (v := iE K N L e X Y j) (A := blkW L j X) (Bw := blkW L j Y)
      (by rw [length_iE hK hN hL he hY j (by omega), hL])
      (by rw [length_blkW (le_trans (Nat.mul_le_mul_right L hj) hY), hL])
    rw [hL] at this; exact this

theorem run_inner {K N L n : ℕ} (hL : N * K = L) {s : Store 40} (h : MPre K N s)
    (h23 : (s 23).length = L) (h37 : n * L ≤ (s 37).length) (h6 : n * L ≤ (s 6).length)
    (h31 : (s 31).length = n) (h32 : s 32 = []) :
    run inner s = Function.update (Function.update (Function.update s 37 (rot (n * L) (s 37))) 6
      (rot (n * L) (s 6))) 23 (iE K N L (s 23) (s 37) (s 6) n) := by
  have hK := h.hK
  have hN := h.hN
  have hlen := length_iE hK hN hL (X := s 37) h23 h6
  let G : ℕ → Store 40 := fun j => Function.update (Function.update (Function.update s
    37 (rot (j * L) (s 37))) 6 (rot (j * L) (s 6))) 23 (iE K N L (s 23) (s 37) (s 6) j)
  have hG0 : G 0 = s := by
    funext i
    simp only [G, Nat.zero_mul, rot_zero, iE, Function.update_apply]
    split_ifs <;> first | rfl | (subst_vars; rfl)
  have hloop := run_cloop 32 31 iBody G s hG0 (by rw [h31]; simp [G, h32]) (by
    rw [h31]
    intro j hj w
    have hjL : j * L + L ≤ n * L := by
      have := Nat.mul_le_mul_right L (show j + 1 ≤ n by omega); rw [Nat.succ_mul] at this
      exact this
    set t := Function.update (G j) 32 w
    have tv : ∀ i : Fin 40, i ≠ 6 → i ≠ 23 → i ≠ 32 → i ≠ 37 → t i = s i := fun i a b c d => by
      simp [t, G, a, b, c, d]
    have t23 : t 23 = iE K N L (s 23) (s 37) (s 6) j := by simp [t, G]
    have t37 : t 37 = rot (j * L) (s 37) := by simp [t, G]
    have t6 : t 6 = rot (j * L) (s 6) := by simp [t, G]
    have hpre : MPre K N t := h.congr fun i a1 a2 a3 a4 a5 a6 a7 a8 => tv i a2 a3 a5 a8
    rw [run_iBody hL hpre (by rw [t23]; exact hlen j hj.le)
      (by rw [t37, length_rot _ _ (by omega)]; omega)
      (by rw [t6, length_rot _ _ (by omega)]; omega)]
    rw [t23, t37, t6, take_rot (by omega), take_rot (by omega), rot_rot (by omega),
      rot_rot (by omega)]
    have e2 : rmacW K N (iE K N L (s 23) (s 37) (s 6) j) (((s 37).drop (j * L)).take L)
        (((s 6).drop (j * L)).take L) = iE K N L (s 23) (s 37) (s 6) (j + 1) := rfl
    rw [e2, ← Nat.succ_mul]
    funext i
    simp only [t, G, Function.update_apply]
    split_ifs <;> first | rfl | (subst_vars; first | contradiction | simp_all))
  rw [inner, hloop, h31]

/-- The accumulator register of the middle loop after `b` rounds. -/
def mReg (K N L n : ℕ) (e q Xr Y : List Bool) : ℕ → List Bool
  | 0 => e
  | b + 1 => iE K N L (blkW L b q) Xr (rot (b * (n * L)) Y) n

theorem length_mReg {K N L n p : ℕ} (hK : 0 < K) (hN : 0 < N) (hL : N * K = L)
    {e q Xr Y : List Bool} (he : e.length = L) (hq : p * L ≤ q.length)
    (hY : Y.length = p * (n * L)) : ∀ b ≤ p, (mReg K N L n e q Xr Y b).length = L
  | 0, _ => he
  | b + 1, hb => by
    rw [mReg]
    refine length_iE hK hN hL (length_blkW (le_trans (Nat.mul_le_mul_right L hb) hq)) ?_ n le_rfl
    rw [length_rot', hY]
    exact Nat.le_mul_of_pos_left _ (by omega)

theorem run_mid {K N L n p : ℕ} (hL : N * K = L) {s : Store 40} (h : MPre K N s)
    (h23 : (s 23).length = L) (h37 : (s 37).length = n * L) (h6 : (s 6).length = p * (n * L))
    (h28 : p * L ≤ (s 28).length) (h31 : (s 31).length = n) (h32 : s 32 = [])
    (h33 : (s 33).length = p) (h34 : s 34 = []) :
    run mid s = Function.update (Function.update (Function.update s 6 (rot (p * (n * L)) (s 6)))
      28 ((s 28).drop (p * L) ++ (List.range p).flatMap (mReg K N L n (s 23) (s 28) (s 37) (s 6))))
      23 (mReg K N L n (s 23) (s 28) (s 37) (s 6) p) := by
  have hK := h.hK
  have hN := h.hN
  have h26 : (s 26).length = L := hL ▸ h.h26
  set reg := mReg K N L n (s 23) (s 28) (s 37) (s 6) with hreg
  have hlen := length_mReg hK hN hL (Xr := s 37) h23 h28 h6
  let fl : ℕ → List Bool := fun b => (List.range b).flatMap reg
  have hfl : ∀ b ≤ p, (fl b).length = b * L := fun b hb =>
    flatMap_range_len fun c hc => hlen c (by omega)
  let G : ℕ → Store 40 := fun b => Function.update (Function.update (Function.update s
    6 (rot (b * (n * L)) (s 6))) 28 ((s 28).drop (b * L) ++ fl b)) 23 (reg b)
  have hG0 : G 0 = s := by
    funext i
    simp only [G, fl, reg, mReg, Nat.zero_mul, List.drop_zero, List.range_zero, List.flatMap_nil,
      List.append_nil, rot_zero, Function.update_apply]
    split_ifs <;> first | rfl | (subst_vars; rfl)
  have hloop := run_cloop 34 33 mBody G s hG0 (by rw [h33]; simp [G, h34]) (by
    rw [h33]
    intro b hb w
    have hbL : b * L + L ≤ p * L := by
      have := Nat.mul_le_mul_right L (show b + 1 ≤ p by omega); rw [Nat.succ_mul] at this
      exact this
    have hbn : b * (n * L) + n * L ≤ p * (n * L) := by
      have := Nat.mul_le_mul_right (n * L) (show b + 1 ≤ p by omega); rw [Nat.succ_mul] at this
      exact this
    set t := Function.update (G b) 34 w
    have tv : ∀ i : Fin 40, i ≠ 6 → i ≠ 23 → i ≠ 28 → i ≠ 34 → t i = s i := fun i a1 a2 a3 a4 => by
      simp [t, G, a1, a2, a3, a4]
    have t23 : t 23 = reg b := by simp [t, G]
    have t28 : t 28 = (s 28).drop (b * L) ++ fl b := by simp [t, G]
    have t6 : t 6 = rot (b * (n * L)) (s 6) := by simp [t, G]
    have hq : L ≤ ((s 28).drop (b * L)).length := by simp only [List.length_drop]; omega
    have hrb : (reg b).length = L := hlen b hb.le
    have d1 : (reg b).drop L = [] := List.drop_eq_nil_of_le (le_of_eq hrb)
    have d2 : (reg b).take L = reg b := List.take_of_length_le (le_of_eq hrb)
    simp only [mBody, run_seq]
    rw [run_swapG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) t
      (by rw [tv 27 (by decide) (by decide) (by decide) (by decide), h.h27])
      (by rw [tv 18 (by decide) (by decide) (by decide) (by decide), h.h18])
      (by rw [tv 26 (by decide) (by decide) (by decide) (by decide), h26, t23, hrb])
      (by rw [tv 26 (by decide) (by decide) (by decide) (by decide), h26, t28,
        List.length_append]; omega),
      tv 26 (by decide) (by decide) (by decide) (by decide), h26, t23, t28,
      List.drop_append_of_le_length hq, List.take_append_of_le_length hq, List.drop_drop, d1,
      List.nil_append, d2]
    set t1 := Function.update (Function.update t 28 ((s 28).drop (b * L + L) ++ fl b ++ reg b))
      23 (((s 28).drop (b * L)).take L)
    have v1 : ∀ i : Fin 40, i ≠ 6 → i ≠ 23 → i ≠ 28 → i ≠ 34 → t1 i = s i :=
      fun i a1 a2 a3 a4 => by simp [t1, a2, a3, tv i a1 a2 a3 a4]
    have hpre : MPre K N t1 := h.congr fun i a1 a2 a3 a4 a5 a6 a7 a8 => v1 i a2 a3 a4 a6
    have t1_6 : t1 6 = rot (b * (n * L)) (s 6) := by simp [t1, t6]
    have t1_23 : t1 23 = ((s 28).drop (b * L)).take L := by simp [t1]
    have t1_37 : t1 37 = s 37 := v1 37 (by decide) (by decide) (by decide) (by decide)
    rw [run_inner hL hpre (by rw [t1_23]; simp; omega) (by rw [t1_37, h37])
      (by rw [t1_6, length_rot', h6]; exact hbn.trans' (by omega))
      (by rw [v1 31 (by decide) (by decide) (by decide) (by decide), h31])
      (by simp [t1, t, G, h32]),
      t1_6, t1_23, t1_37, rot_rot (by rw [h6]; exact hbn)]
    rw [show rot (n * L) (s 37) = s 37 by rw [← h37, rot_length]]
    have e1 : (s 28).drop (b * L + L) ++ fl b ++ reg b = (s 28).drop ((b + 1) * L) ++ fl (b + 1) := by
      simp only [fl, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc, Nat.succ_mul]
    have e2 : iE K N L (((s 28).drop (b * L)).take L) (s 37) (rot (b * (n * L)) (s 6)) n =
        reg (b + 1) := rfl
    rw [e2, ← Nat.succ_mul]
    funext i
    simp only [t1, t, G, Function.update_apply]
    split_ifs <;> first | rfl | (subst_vars; first | contradiction | simp_all [Nat.succ_mul]))
  rw [mid, hloop, h33]

/-- The accumulator register of the outer loop after `k` ring products. -/
def oReg (K N L n p : ℕ) (e q X Y : List Bool) : ℕ → List Bool
  | 0 => e
  | k + 1 => iE K N L (blkW L k q) (blkW (n * L) (k / p) X) (rot (k % p * (n * L)) Y) n

/-- The queue after the loops. -/
def mRes (K N L n m p : ℕ) (q X Y : List Bool) : List Bool :=
  (List.range (m * p)).flatMap fun k => oReg K N L n p [] q X Y (k + 1)

theorem blkW_append {L b : ℕ} {A B : List Bool} (h : (b + 1) * L ≤ A.length) :
    blkW L b (A ++ B) = blkW L b A := by
  rw [Nat.succ_mul] at h
  simp only [blkW]
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem blkW_drop {L b c : ℕ} {q : List Bool} : blkW L b (q.drop (c * L)) = blkW L (c + b) q := by
  simp only [blkW, List.drop_drop, Nat.add_mul]

theorem length_oReg {K N L n m p : ℕ} (hK : 0 < K) (hN : 0 < N) (hL : N * K = L) (hp : 0 < p)
    {e q X Y : List Bool} (he : e.length = L) (hq : q.length = m * p * L)
    (hY : Y.length = p * (n * L)) : ∀ k ≤ m * p, (oReg K N L n p e q X Y k).length = L
  | 0, _ => he
  | k + 1, hk => by
    rw [oReg]
    refine length_iE hK hN hL (length_blkW (by rw [hq]; exact Nat.mul_le_mul_right L hk)) ?_ n
      le_rfl
    rw [length_rot', hY]
    exact Nat.le_mul_of_pos_left _ hp

theorem oReg_succ_congr {K N L n p : ℕ} (e e' q X Y : List Bool) (k : ℕ) :
    oReg K N L n p e q X Y (k + 1) = oReg K N L n p e' q X Y (k + 1) := rfl

theorem run_outer {K N L n m p : ℕ} (hL : N * K = L) {s : Store 40} (h : MPre K N s)
    (hm : 0 < m) (hp : 0 < p) (h23 : (s 23).length = L)
    (h37 : s 37 = List.replicate (n * L) false) (h8 : (s 8).length = n * L) (h5 : (s 5).length = m * (n * L))
    (h6 : (s 6).length = p * (n * L)) (h28 : (s 28).length = m * p * L)
    (h31 : (s 31).length = n) (h32 : s 32 = []) (h33 : (s 33).length = p) (h34 : s 34 = [])
    (h35 : (s 35).length = m) (h36 : s 36 = []) :
    run outer s = Function.update s 28 (mRes K N L n m p (s 28) (s 5) (s 6)) := by
  have hK := h.hK
  have hN := h.hN
  have h26 : (s 26).length = L := hL ▸ h.h26
  set reg := oReg K N L n p (s 23) (s 28) (s 5) (s 6) with hreg
  have hlen : ∀ k ≤ m * p, (reg k).length = L := length_oReg hK hN hL hp h23 h28 h6
  let fl : ℕ → List Bool := fun k => (List.range k).flatMap reg
  have hfl : ∀ k ≤ m * p, (fl k).length = k * L := fun k hk =>
    flatMap_range_len fun c hc => hlen c (by omega)
  let G : ℕ → Store 40 := fun a => Function.update (Function.update (Function.update s
    5 (rot (a * (n * L)) (s 5))) 28 ((s 28).drop (a * p * L) ++ fl (a * p))) 23 (reg (a * p))
  have hG0 : G 0 = s := by
    funext i
    simp only [G, fl, reg, oReg, Nat.zero_mul, List.drop_zero, List.range_zero, List.flatMap_nil,
      List.append_nil, rot_zero, Function.update_apply]
    split_ifs <;> first | rfl | (subst_vars; rfl)
  have hloop := run_cloop 36 35 oBody G s hG0 (by rw [h35]; simp [G, h36]) (by
    rw [h35]
    intro a ha w
    have hapL : a * p * L + p * L ≤ m * p * L := by
      have := Nat.mul_le_mul_right (p * L) (show a + 1 ≤ m by omega)
      rw [Nat.succ_mul] at this
      calc a * p * L + p * L = a * (p * L) + p * L := by ring
        _ ≤ m * (p * L) := this
        _ = m * p * L := by ring
    have hanL : a * (n * L) + n * L ≤ m * (n * L) := by
      have := Nat.mul_le_mul_right (n * L) (show a + 1 ≤ m by omega); rw [Nat.succ_mul] at this
      exact this
    have hap : a * p + p ≤ m * p := by
      have := Nat.mul_le_mul_right p (show a + 1 ≤ m by omega); rw [Nat.succ_mul] at this
      exact this
    set t := Function.update (G a) 36 w
    have tv : ∀ i : Fin 40, i ≠ 5 → i ≠ 23 → i ≠ 28 → i ≠ 36 → t i = s i := fun i a1 a2 a3 a4 => by
      simp [t, G, a1, a2, a3, a4]
    have t5 : t 5 = rot (a * (n * L)) (s 5) := by simp [t, G]
    have t37 : t 37 = List.replicate (n * L) false := by
      rw [tv 37 (by decide) (by decide) (by decide) (by decide), h37]
    simp only [oBody, run_seqs_cons, run_seqs_nil]
    have t8 : t 8 = s 8 := tv 8 (by decide) (by decide) (by decide) (by decide)
    rw [run_loadG (by decide) (by decide) (by decide) t
      (by rw [tv 27 (by decide) (by decide) (by decide) (by decide), h.h27])
      (by rw [t8, t37, h8, List.length_replicate])
      (by rw [t8, t5, length_rot', h5, h8]; exact le_trans (by omega) hanL), t8, h8, t37, t5,
      List.drop_replicate, Nat.sub_self, List.replicate_zero,
      List.nil_append, take_rot (by rw [h5]; exact hanL), rot_rot (by rw [h5]; exact hanL)]
    set t1 := Function.update (Function.update t 37 (((s 5).drop (a * (n * L))).take (n * L))) 5
      (rot (a * (n * L) + n * L) (s 5))
    have v1 : ∀ i : Fin 40, i ≠ 5 → i ≠ 23 → i ≠ 28 → i ≠ 36 → i ≠ 37 → t1 i = s i :=
      fun i a1 a2 a3 a4 a5 => by simp [t1, a1, a5, tv i a1 a2 a3 a4]
    have hpre : MPre K N t1 := h.congr fun i a1 a2 a3 a4 a5 a6 a7 a8 => v1 i a1 a3 a4 a7 a8
    have t1_23 : t1 23 = reg (a * p) := by simp [t1, t, G]
    have t1_28 : t1 28 = (s 28).drop (a * p * L) ++ fl (a * p) := by simp [t1, t, G]
    have t1_37 : t1 37 = blkW (n * L) a (s 5) := by simp [t1, blkW]
    have t1_6 : t1 6 = s 6 := v1 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hq : p * L ≤ ((s 28).drop (a * p * L)).length := by simp only [List.length_drop]; omega
    rw [run_mid hL hpre (by rw [t1_23]; exact hlen _ (by omega))
      (by rw [t1_37]; exact length_blkW (by rw [h5, Nat.succ_mul]; exact hanL))
      (by rw [t1_6, h6]) (by rw [t1_28, List.length_append]; omega)
      (by rw [v1 31 (by decide) (by decide) (by decide) (by decide) (by decide), h31])
      (by rw [v1 32 (by decide) (by decide) (by decide) (by decide) (by decide), h32])
      (by rw [v1 33 (by decide) (by decide) (by decide) (by decide) (by decide), h33])
      (by rw [v1 34 (by decide) (by decide) (by decide) (by decide) (by decide), h34]),
      t1_6, t1_23, t1_28, t1_37, show rot (p * (n * L)) (s 6) = s 6 by rw [← h6, rot_length],
      List.drop_append_of_le_length hq, List.drop_drop]
    -- the registers of the middle loop are those of the outer loop
    have hm : ∀ b ≤ p, mReg K N L n (reg (a * p)) ((s 28).drop (a * p * L) ++ fl (a * p))
        (blkW (n * L) a (s 5)) (s 6) b = reg (a * p + b) := by
      intro b hb
      cases b with
      | zero => rfl
      | succ b =>
        simp only [mReg, reg, ← Nat.add_assoc, oReg]
        have hdiv : (a * p + b) / p = a := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega)]; simp
        have hmod : (a * p + b) % p = b := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hb1 := Nat.mul_le_mul_right L (show b + 1 ≤ p by omega)
        rw [hdiv, hmod, blkW_append (by simp only [List.length_drop]; rw [h28]; omega),
          show a * p * L = (a * p) * L from rfl, blkW_drop]
    have hfm : (List.range p).flatMap (mReg K N L n (reg (a * p))
        ((s 28).drop (a * p * L) ++ fl (a * p)) (blkW (n * L) a (s 5)) (s 6)) =
        (List.range p).flatMap fun b => reg (a * p + b) :=
      List.flatMap_congr fun b hb => hm b (List.mem_range.mp hb).le
    have hfl2 : fl (a * p) ++ (List.range p).flatMap (fun b => reg (a * p + b)) =
        fl ((a + 1) * p) := by
      simp only [fl, Nat.succ_mul, List.range_add, List.flatMap_append, List.flatMap_map]
    rw [hfm, hm p le_rfl, List.append_assoc, hfl2]
    have e3 : a * p * L + p * L = (a + 1) * p * L := by ring
    have e4 : a * (n * L) + n * L = (a + 1) * (n * L) := by ring
    have e5 : a * p + p = (a + 1) * p := by ring
    simp only [e5]
    have hb37 : (((s 5).drop (a * (n * L))).take (n * L)).length = n * L := by simp; omega
    have r37 : List.replicate (((s 5).drop (a * (n * L))).take (n * L)).length false = s 37 := by
      rw [hb37, h37]
    funext i
    simp only [run_setZero, t1, t, G, Function.update_apply, e4, r37]
    split_ifs <;> first | rfl | (subst_vars; first | contradiction | simp_all))
  simp only [outer, run_seq, hloop, h35]
  have gv : ∀ i : Fin 40, i ≠ 5 → i ≠ 23 → i ≠ 28 → G m i = s i := fun i a b c => by
    simp [G, a, b, c]
  have g23 : G m 23 = reg (m * p) := by simp [G]
  have g28 : G m 28 = fl (m * p) := by
    simp [G, List.drop_eq_nil_of_le (show (s 28).length ≤ m * p * L by rw [h28])]
  have hr5 : rot (m * (n * L)) (s 5) = s 5 := by rw [← h5, rot_length]
  have hmp : 0 < m * p := Nat.mul_pos hm hp
  have hfn : fl (m * p) = reg 0 ++ (List.range (m * p - 1)).flatMap (fun k => reg (k + 1)) := by
    obtain ⟨k, hk⟩ : ∃ k, m * p = k + 1 := ⟨m * p - 1, by omega⟩
    simp only [fl, hk, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      Nat.add_sub_cancel]
  rw [run_swapG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (G m)
    (by rw [gv 27 (by decide) (by decide) (by decide), h.h27])
    (by rw [gv 18 (by decide) (by decide) (by decide), h.h18])
    (by rw [gv 26 (by decide) (by decide) (by decide), h26, g23, hlen _ le_rfl])
    (by rw [gv 26 (by decide) (by decide) (by decide), h26, g28, hfl _ le_rfl];
        exact Nat.le_mul_of_pos_left L hmp),
    gv 26 (by decide) (by decide) (by decide), h26, g23, g28]
  have l0 : (reg 0).length = L := hlen 0 (Nat.zero_le _)
  have ln : (reg (m * p)).length = L := hlen _ le_rfl
  rw [hfn, List.drop_left' l0, List.take_left' l0, List.drop_eq_nil_of_le (le_of_eq ln),
    List.nil_append, List.take_of_length_le (le_of_eq ln)]
  have e3 : (List.range (m * p - 1)).flatMap (fun k => reg (k + 1)) ++ reg (m * p) =
      mRes K N L n m p (s 28) (s 5) (s 6) := by
    obtain ⟨k, hk⟩ : ∃ k, m * p = k + 1 := ⟨m * p - 1, by omega⟩
    simp only [mRes, hk, Nat.add_sub_cancel, List.range_succ, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  rw [e3]
  funext i
  simp only [G, Function.update_apply]
  split_ifs <;> first | rfl | (subst_vars; first | contradiction | simp_all [reg, oReg, hr5])

/-! ### Values -/

theorem decW_iE {K N L : ℕ} (hK : 0 < K) (hN : 0 < N) (hL : N * K = L) {e X Y : List Bool}
    (he : e.length = L) {J : ℕ} (hX : J * L ≤ X.length) (hY : J * L ≤ Y.length) :
    ∀ j ≤ J, decW N K (iE K N L e X Y j) = decW N K e +
      ∑ c ∈ Finset.range j, decW N K (blkW L c X) * decW N K (blkW L c Y)
  | 0, _ => by simp [iE]
  | j + 1, hj => by
    rw [iE, decW_rmacW hK hN (by rw [length_iE hK hN hL he hY j (by omega), hL])
      (by rw [length_blkW (le_trans (Nat.mul_le_mul_right L hj) hY), hL]),
      decW_iE hK hN hL he hX hY j (by omega), Finset.sum_range_succ, add_assoc]

theorem blkW_blkW {L n a c : ℕ} (X : List Bool) (hc : c < n) :
    blkW L c (blkW (n * L) a X) = blkW L (a * n + c) X := by
  have h1 : c * L + L ≤ n * L := by
    have := Nat.mul_le_mul_right L (show c + 1 ≤ n by omega); rw [Nat.succ_mul] at this
    exact this
  simp only [blkW, List.drop_take, List.take_take, List.drop_drop]
  rw [Nat.min_eq_left (by omega), show a * (n * L) + c * L = (a * n + c) * L by ring]

/-- **The value of the loops**: ring element `k` of the queue gains
`Σ_c X_{⌊k/p⌋ c} Y_{(k mod p) c}`. -/
theorem decW_mRes {K N L n m p : ℕ} (hK : 0 < K) (hN : 0 < N) (hL : N * K = L) (hp : 0 < p)
    {q X Y : List Bool} (hq : q.length = m * p * L) (hX : X.length = m * (n * L))
    (hY : Y.length = p * (n * L)) :
    (mRes K N L n m p q X Y).length = m * p * L ∧ ∀ k < m * p,
      decW N K (blkW L k (mRes K N L n m p q X Y)) = decW N K (blkW L k q) +
        ∑ c ∈ Finset.range n, decW N K (blkW L (k / p * n + c) X) *
          decW N K (blkW L (k % p * n + c) Y) := by
  have hl : ∀ k < m * p, (oReg K N L n p [] q X Y (k + 1)).length = L := by
    intro k hk
    rw [oReg]
    refine length_iE hK hN hL (length_blkW (by rw [hq]; exact Nat.mul_le_mul_right L hk)) ?_ n
      le_rfl
    rw [length_rot', hY]
    exact Nat.le_mul_of_pos_left _ hp
  refine ⟨flatMap_range_len hl, fun k hk => ?_⟩
  rw [mRes, blkW_flatMap hl hk, oReg]
  have hk1 : (k + 1) * L ≤ q.length := by rw [hq]; exact Nat.mul_le_mul_right L hk
  have hdiv : k / p < m := (Nat.div_lt_iff_lt_mul hp).mpr hk
  have hmod : k % p < p := Nat.mod_lt _ hp
  have hXr : (blkW (n * L) (k / p) X).length = n * L :=
    length_blkW (by rw [hX]; exact Nat.mul_le_mul_right _ hdiv)
  have hYr : n * L ≤ (rot (k % p * (n * L)) Y).length := by
    rw [length_rot', hY]; exact Nat.le_mul_of_pos_left _ hp
  rw [decW_iE hK hN hL (length_blkW hk1) (le_of_eq hXr.symm) hYr n le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := Finset.mem_range.mp hc
  rw [blkW_blkW _ hc']
  congr 2
  have hb : k % p * (n * L) + c * L + L ≤ Y.length := by
    rw [hY]
    have h1 : k % p * (n * L) + c * L + L = (k % p * n + c + 1) * L := by ring
    have h2 : k % p * n + c + 1 ≤ p * n := by nlinarith
    rw [h1]
    calc (k % p * n + c + 1) * L ≤ p * n * L := Nat.mul_le_mul_right L h2
      _ = p * (n * L) := by ring
  rw [blkW_rot hb, blkW, show k % p * (n * L) + c * L = (k % p * n + c) * L by ring]

/-! ### Running time -/

/-- The steps of a loop of `w` rounds of `R` steps each (`w = 0` included). -/
def cLp (M w R : ℕ) : ℕ := 2 * M + 4 + if w = 0 then 1 else w * (2 * M + 4 + R)

/-- A loop whose rounds cost `R` on every store agreeing with `s0` on the tapes `P` that the
body preserves. -/
theorem cnt_cloop_pres {k : ℕ} (M : ℕ) (C W : Fin k) (body : Prog k) (hc : body.CoinFree)
    (P : Fin k → Prop) (hP : ∀ i, P i → body.Preserves i) (hC : ¬ P C) (R : ℕ) (s0 : Store k)
    (hR : ∀ t : Store k, (∀ i, P i → t i = s0 i) → cnt M body t = R) (s : Store k)
    (hs : ∀ i, P i → s i = s0 i) : cnt M (cloop C W body) s = cLp M (s W).length R := by
  have ne : ∀ i, P i → i ≠ C := fun i hi h => hC (h ▸ hi)
  have hit : ∀ j, ∀ i, P i → ((roundStep C body)^[j] (Function.update s C (s W))) i = s0 i := by
    intro j
    induction j with
    | zero => intro i hi; simp [Function.update_apply, ne i hi, hs i hi]
    | succ j ih =>
      intro i hi
      rw [Function.iterate_succ_apply']
      simp only [roundStep]
      rw [run_eq_of_preserves body hc (hP i hi)]
      simp [Tape.tailAt, Function.update_apply, ne i hi, ih i hi]
  have e : cnt M (cloop C W body) s =
      2 * M + 3 + cnt M (.loop C body) (Function.update s C (s W)) := rfl
  rw [e, cnt_loop_const M C body _ (R := R) fun j _ => hR _ fun i hi => by
    simp [Tape.tailAt, Function.update_apply, ne i hi, hit j i hi], Function.update_self, cLp]
  by_cases h : s W = []
  · simp [h]
  · have : (s W).length ≠ 0 := fun h' => h (List.length_eq_zero_iff.mp h')
    simp [h, this]; ring

theorem cnt_loadG' (M : ℕ) {k : ℕ} (C W S x : Fin k) (s : Store k) :
    cnt M (loadG C W S x) s = cLp M (s W).length (4 * M + 8) :=
  cnt_cloop_pres M C W (loadStep S x) rfl (fun _ => False) (fun _ h => h.elim) id _ s
    (fun t _ => cnt_loadStep M S x t) s (fun _ h => h.elim)

theorem cnt_swapG' (M : ℕ) {k : ℕ} (C W q a f : Fin k) (s : Store k) :
    cnt M (swapG C W q a f) s = cLp M (s W).length (10 * M + 17) :=
  cnt_cloop_pres M C W (swapStep q a f) rfl (fun _ => False) (fun _ h => h.elim) id _ s
    (fun t _ => cnt_swapStep M q a f t) s (fun _ h => h.elim)

/-- The steps of one round of the inner loop. -/
def cIB (M K N L : ℕ) : ℕ :=
  cLp M L (4 * M + 8) + cLp M L (4 * M + 8) + cRmac M K N + 3 * (2 * M + 3)

/-- The steps of the inner loop. -/
def cIn (M K N L n : ℕ) : ℕ := cLp M n (cIB M K N L)

/-- The steps of the middle loop. -/
def cMid (M K N L n p : ℕ) : ℕ := cLp M p (cLp M L (10 * M + 17) + cIn M K N L n)

/-- The steps of the loops. -/
def cOut (M K N L n m p : ℕ) : ℕ :=
  cLp M m (cLp M (n * L) (4 * M + 8) + cMid M K N L n p + (2 * M + 3)) + cLp M L (10 * M + 17)

theorem coinFree_iBody : iBody.CoinFree := rfl
theorem coinFree_mBody : mBody.CoinFree := rfl
theorem coinFree_oBody : oBody.CoinFree := rfl
theorem coinFree_outer : outer.CoinFree := rfl
theorem noGrow_outer : outer.NoGrow := rfl

theorem cnt_iBody (M : ℕ) {K N L : ℕ} (hK : 0 < K) (hN : 0 < N) (t : Store 40)
    (h26 : (t 26).length = L) (h11 : (t 11).length = K) (h20 : (t 20).length = N) :
    cnt M iBody t = cIB M K N L := by
  have p1 : ∀ i : Fin 40, i = 11 ∨ i = 20 ∨ i = 26 → (loadG 27 26 24 37 : Prog 40).Preserves i ∧
      (loadG 27 26 25 6 : Prog 40).Preserves i := by
    intro i hi; rcases hi with rfl | rfl | rfl <;>
      exact ⟨preserves_of_preservesB rfl, preserves_of_preservesB rfl⟩
  have e : ∀ i : Fin 40, i = 11 ∨ i = 20 ∨ i = 26 →
      run (loadG 27 26 25 6) (run (loadG 27 26 24 37) t) i = t i := fun i hi =>
    (run_eq_of_preserves (loadG 27 26 25 6 : Prog 40) rfl (p1 i hi).2 _).trans
      (run_eq_of_preserves (loadG 27 26 24 37 : Prog 40) rfl (p1 i hi).1 t)
  have e' : run (loadG 27 26 24 37) t 26 = t 26 :=
    run_eq_of_preserves (loadG 27 26 24 37 : Prog 40) rfl (p1 26 (by simp)).1 t
  simp only [iBody, seqs, cnt]
  rw [cnt_loadG', cnt_loadG', e', h26, cnt_rmac M hK hN (by rw [e 11 (by simp), h11])
    (by rw [e 20 (by simp), h20])]
  simp only [setZero, cnt, Prim.pad, cIB]
  ring

theorem cnt_mid (M : ℕ) {K N L n p : ℕ} (hK : 0 < K) (hN : 0 < N) (t : Store 40)
    (h26 : (t 26).length = L) (h11 : (t 11).length = K) (h20 : (t 20).length = N)
    (h31 : (t 31).length = n) (h33 : (t 33).length = p) : cnt M mid t = cMid M K N L n p := by
  rw [mid, cnt_cloop_pres M 34 33 mBody rfl (fun i => i = 11 ∨ i = 20 ∨ i = 26 ∨ i = 31)
    (fun i hi => by rcases hi with rfl | rfl | rfl | rfl <;> exact preserves_of_preservesB rfl)
    (by decide) _ t (fun u hu => ?_) t (fun _ _ => rfl), h33, cMid]
  have ps : ∀ i : Fin 40, i = 11 ∨ i = 20 ∨ i = 26 ∨ i = 31 →
      run (swapG 27 26 28 23 18) u i = t i := fun i hi => by
    rw [run_eq_of_preserves (swapG 27 26 28 23 18 : Prog 40) rfl (by
      rcases hi with rfl | rfl | rfl | rfl <;> exact preserves_of_preservesB rfl), hu i hi]
  simp only [mBody, cnt]
  rw [cnt_swapG', hu 26 (by simp), h26, inner, cnt_cloop_pres M 32 31 iBody rfl
    (fun i => i = 11 ∨ i = 20 ∨ i = 26)
    (fun i hi => by rcases hi with rfl | rfl | rfl <;> exact preserves_of_preservesB rfl)
    (by decide) (cIB M K N L) t (fun v hv => cnt_iBody M hK hN v (by rw [hv 26 (by simp), h26])
      (by rw [hv 11 (by simp), h11]) (by rw [hv 20 (by simp), h20])) _
    (fun i hi => ps i (by rcases hi with h | h | h <;> simp [h])),
    ps 31 (by simp), h31, cIn]

theorem cnt_outer (M : ℕ) {K N L n m p : ℕ} (hK : 0 < K) (hN : 0 < N) (t : Store 40)
    (h8 : (t 8).length = n * L) (h26 : (t 26).length = L) (h11 : (t 11).length = K)
    (h20 : (t 20).length = N) (h31 : (t 31).length = n) (h33 : (t 33).length = p)
    (h35 : (t 35).length = m) : cnt M outer t = cOut M K N L n m p := by
  have hP : ∀ i : Fin 40, i = 8 ∨ i = 11 ∨ i = 20 ∨ i = 26 ∨ i = 31 ∨ i = 33 →
      oBody.Preserves i := fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> exact preserves_of_preservesB rfl
  have hl := cnt_cloop_pres M 36 35 oBody rfl
    (fun i => i = 8 ∨ i = 11 ∨ i = 20 ∨ i = 26 ∨ i = 31 ∨ i = 33) hP (by decide)
    (cLp M (n * L) (4 * M + 8) + cMid M K N L n p + (2 * M + 3)) t (fun u hu => ?_) t
    (fun _ _ => rfl)
  · have e26 : run (cloop 36 35 oBody) t 26 = t 26 :=
      run_eq_of_preserves (cloop 36 35 oBody : Prog 40) rfl (preserves_of_preservesB rfl) t
    simp only [outer, cnt]
    rw [hl, cnt_swapG', e26, h26, h35, cOut]
  · have pl : ∀ i : Fin 40, i = 11 ∨ i = 20 ∨ i = 26 ∨ i = 31 ∨ i = 33 →
        run (loadG 27 8 37 5) u i = t i := fun i hi => by
      rw [run_eq_of_preserves (loadG 27 8 37 5 : Prog 40) rfl (by
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact preserves_of_preservesB rfl),
        hu i (by rcases hi with h | h | h | h | h <;> simp [h])]
    simp only [oBody, seqs, cnt]
    rw [cnt_loadG', hu 8 (by simp), h8, cnt_mid M hK hN _ (by rw [pl 26 (by simp), h26])
      (by rw [pl 11 (by simp), h11]) (by rw [pl 20 (by simp), h20]) (by rw [pl 31 (by simp), h31])
      (by rw [pl 33 (by simp), h33])]
    simp only [setZero, cnt, Prim.pad]
    ring

end SigabaNeo.ComponentMachines.RingArithmetic.MatLoops
