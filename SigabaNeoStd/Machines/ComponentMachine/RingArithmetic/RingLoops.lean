import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.RingMac
import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.Shrink

/-!
# Loops of ring multiply-accumulates

On the tapes of the ring block (`RingMac`), with words of `L = N K` cells per ring element:

* `qBody`: swap the accumulator `E` (`23`) with the head of the queue `Yq` (`28`), load the next
  ring element of the rotating source `Ms` (`30`) into `Bw` (`25`), run `rmac` (`E := E + A · Bw`),
  clear `R` (`22`) and `Bw`;
* `inner`: `n = |Un|` rounds of `qBody` (`Un` on `31`, counter `32`), then a last swap: every ring
  element `c` of the queue becomes `y_c + A · Ms_c` (`run_inner`);
* `oBody`: load the next ring element of `Xs` (`29`) into `A` (`24`), run `inner`, clear `A`;
* `outer`: `m = |Um|` rounds of `oBody` (`Um` on `33`, counter `34`): `y_c := y_c + Σ_a x_a M_{a c}`
  for the ring elements `x_a` of `Xs` and `M_{a c}` of `Ms` in row-major order (`run_outer`).

The swaps and loads use the template `W2` (`26`, of `L` cells) and the counter `27`.
-/

namespace SigabaNeo.ComponentMachines.RingArithmetic

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog

/-- The ring element `c` of a word, `L` cells each. -/
def blkW (L c : ℕ) (w : List Bool) : List Bool := (w.drop (c * L)).take L

/-- The word of `rmac` on the accumulator `v`, `A` and `Bw`. -/
def rmacW (K N : ℕ) (v A Bw : List Bool) : List Bool := (rwords K N A Bw v N).map (!·)

theorem length_rmacW {K N : ℕ} (hK : 0 < K) (hN : 0 < N) {v A Bw : List Bool}
    (hv : v.length = N * K) (hB : Bw.length = N * K) : (rmacW K N v A Bw).length = N * K := by
  rw [rmacW, List.length_map]; exact (rwords_spec hK hN A Bw v hv hB N le_rfl).1

theorem length_blkW {L c : ℕ} {w : List Bool} (h : (c + 1) * L ≤ w.length) :
    (blkW L c w).length = L := by
  rw [Nat.succ_mul] at h; simp only [blkW, List.length_take, List.length_drop]; omega

/-- One round of the inner loop. -/
def qBody : Prog 40 :=
  seqs (swapG 27 26 28 23 18) [loadG 27 26 25 30, rmac, setZero 22, setZero 25]

/-- The inner loop: `y_c := y_c + A · Ms_c` for the `n` ring elements of the queue. -/
def inner : Prog 40 := .seq (cloop 32 31 qBody) (swapG 27 26 28 23 18)

/-- One round of the outer loop. -/
def oBody : Prog 40 := seqs (loadG 27 26 24 29) [inner, setZero 24]

/-- The outer loop. -/
def outer : Prog 40 := cloop 34 33 oBody

/-- The tapes the loops leave alone, at their values. -/
structure QPre (K N : ℕ) (t : Store 40) : Prop where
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
  h25 : t 25 = List.replicate (N * K) false
  h26 : (t 26).length = N * K

theorem QPre.congr {K N : ℕ} {t t' : Store 40} (h : QPre K N t)
    (e : ∀ i : Fin 40, i ≠ 23 → i ≠ 24 → i ≠ 28 → i ≠ 29 → i ≠ 30 → i ≠ 31 → i ≠ 32 → i ≠ 33 →
      i ≠ 34 → t' i = t i) : QPre K N t' := by
  refine ⟨h.hK, h.hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (rw [e 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h.h10)
  | (rw [e 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h.h18)
  | (rw [e 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h.h19)
  | (rw [e 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h.h21)
  | (rw [e 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h.h27)
  | (rw [e 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h.h11)
  | (rw [e 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h.h20)
  | (rw [e 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h.h12)
  | (rw [e 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h.h13)
  | (rw [e 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h.h14)
  | (rw [e 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h.h15)
  | (rw [e 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h.h16)
  | (rw [e 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h.h22)
  | (rw [e 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h.h25)
  | (rw [e 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h.h26)

theorem run_qBody {K N L : ℕ} (hL : N * K = L) {t : Store 40} (h : QPre K N t)
    (h23 : (t 23).length = L)
    (h24 : (t 24).length = L) (h28 : L ≤ (t 28).length) (h30 : L ≤ (t 30).length) :
    run qBody t = Function.update (Function.update (Function.update t
      28 ((t 28).drop L ++ t 23)) 23
      (rmacW K N ((t 28).take L) (t 24) ((t 30).take L))) 30 (rot L (t 30)) := by
  subst hL
  have hK := h.hK
  have hN := h.hN
  have d1 : (t 23).drop (N * K) = [] := List.drop_eq_nil_of_le (by rw [h23])
  have d2 : (t 23).take (N * K) = t 23 := List.take_of_length_le (by rw [h23])
  simp only [qBody, run_seqs_cons, run_seqs_nil]
  rw [run_swapG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) t h.h27 h.h18
    (by rw [h.h26, h23]) (by rw [h.h26]; exact h28), h.h26, d1, d2, List.nil_append]
  set t1 := Function.update (Function.update t 28 ((t 28).drop (N * K) ++ t 23)) 23
    ((t 28).take (N * K))
  have v1 : ∀ i : Fin 40, i ≠ 23 → i ≠ 28 → t1 i = t i := fun i a b => by simp [t1, a, b]
  rw [run_loadG (by decide) (by decide) (by decide) t1 (by rw [v1 27 (by decide) (by decide), h.h27])
    (by rw [v1 26 (by decide) (by decide), v1 25 (by decide) (by decide), h.h26, h.h25]; simp)
    (by rw [v1 26 (by decide) (by decide), v1 30 (by decide) (by decide), h.h26]; exact h30),
    v1 26 (by decide) (by decide), v1 25 (by decide) (by decide), v1 30 (by decide) (by decide),
    h.h26, h.h25]
  have d3 : (List.replicate (N * K) false).drop (N * K) = [] := by simp
  rw [d3, List.nil_append]
  set t2 := Function.update (Function.update t1 25 ((t 30).take (N * K))) 30 (rot (N * K) (t 30))
  have v2 : ∀ i : Fin 40, i ≠ 23 → i ≠ 25 → i ≠ 28 → i ≠ 30 → t2 i = t i := fun i a b c d => by
    simp [t2, b, d, v1 i a c]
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
    · simp [t2, t1]; omega
    · rw [v2 24 (by decide) (by decide) (by decide) (by decide), h24]
    · simp [t2]; omega
  rw [run_rmac hpre]
  have e23 : t2 23 = (t 28).take (N * K) := by simp [t2, t1]
  have e24 : t2 24 = t 24 := v2 24 (by decide) (by decide) (by decide) (by decide)
  have e25 : t2 25 = (t 30).take (N * K) := by simp [t2]
  have hl : (rreg K (t2 25) (t2 22) N).length = K :=
    length_rreg (by rw [e25]; simp; omega) hpre.h22 N le_rfl
  rw [e23, e24, e25]
  funext i
  simp only [run_setZero, Function.update_apply, t2, t1]
  split_ifs <;> first | rfl | (subst_vars; first | contradiction | simp_all [h.h22, h.h25])

/-- The accumulator register of the inner loop after `c` rounds. -/
def iReg (K N L : ℕ) (e A q Ms : List Bool) : ℕ → List Bool
  | 0 => e
  | c + 1 => rmacW K N (blkW L c q) A (blkW L c Ms)

/-- The ring elements of the queue after the inner loop. -/
def iRes (K N L n : ℕ) (A q Ms : List Bool) : List Bool :=
  (List.range n).flatMap fun c => rmacW K N (blkW L c q) A (blkW L c Ms)

theorem flatMap_range_len {f : ℕ → List Bool} {L : ℕ} : ∀ {j : ℕ}, (∀ c < j, (f c).length = L) →
    ((List.range j).flatMap f).length = j * L
  | 0, _ => by simp
  | j + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      flatMap_range_len fun c hc => h c (by omega)]
    simp [h j (by omega), Nat.succ_mul]

theorem run_inner {K N L n : ℕ} (hL : N * K = L) {s : Store 40} (h : QPre K N s) (hn : 0 < n)
    (h23 : (s 23).length = L) (h24 : (s 24).length = L) (h28 : (s 28).length = n * L)
    (h30 : n * L ≤ (s 30).length) (h31 : (s 31).length = n) (h32 : s 32 = []) :
    run inner s = Function.update (Function.update s 28 (iRes K N L n (s 24) (s 28) (s 30))) 30
      (rot (n * L) (s 30)) := by
  have hK := h.hK
  have hN := h.hN
  have h26 : (s 26).length = L := hL ▸ h.h26
  set reg := iReg K N L (s 23) (s 24) (s 28) (s 30) with hreg
  have hlen : ∀ j ≤ n, (reg j).length = L := by
    intro j hj
    cases j with
    | zero => exact h23
    | succ j =>
      have h1 : (j + 1) * L ≤ (s 28).length := by rw [h28]; exact Nat.mul_le_mul_right L hj
      have h2 : (j + 1) * L ≤ (s 30).length := le_trans (Nat.mul_le_mul_right L hj) h30
      have := length_rmacW hK hN (v := blkW L j (s 28)) (A := s 24) (Bw := blkW L j (s 30))
        (by rw [length_blkW h1, hL]) (by rw [length_blkW h2, hL])
      rw [hL] at this; exact this
  let fl : ℕ → List Bool := fun j => (List.range j).flatMap reg
  have hfl : ∀ j ≤ n, (fl j).length = j * L := fun j hj =>
    flatMap_range_len fun c hc => hlen c (by omega)
  let G : ℕ → Store 40 := fun j => Function.update (Function.update (Function.update s
    28 ((s 28).drop (j * L) ++ fl j)) 23 (reg j)) 30 (rot (j * L) (s 30))
  have hG0 : G 0 = s := by
    funext i
    simp only [G, fl, reg, iReg, Nat.zero_mul, List.drop_zero, List.range_zero, List.flatMap_nil,
      List.append_nil, rot_zero, Function.update_apply]
    split_ifs <;> first | rfl | (subst_vars; rfl)
  have hloop := run_cloop 32 31 qBody G s hG0 (by rw [h31]; simp [G, h32]) (by
    rw [h31]
    intro j hj w
    have hjL : j * L + L ≤ n * L := by
      have := Nat.mul_le_mul_right L (show j + 1 ≤ n by omega); rw [Nat.succ_mul] at this
      exact this
    set t := Function.update (G j) 32 w
    have tv : ∀ i : Fin 40, i ≠ 23 → i ≠ 28 → i ≠ 30 → i ≠ 32 → t i = s i := fun i a b c d => by
      simp [t, G, a, b, c, d]
    have t23 : t 23 = reg j := by simp [t, G]
    have t24 : t 24 = s 24 := tv 24 (by decide) (by decide) (by decide) (by decide)
    have t28 : t 28 = (s 28).drop (j * L) ++ fl j := by simp [t, G]
    have t30 : t 30 = rot (j * L) (s 30) := by simp [t, G]
    have hq : L ≤ ((s 28).drop (j * L)).length := by simp only [List.length_drop, h28]; omega
    have hpre : QPre K N t := h.congr fun i a1 a2 a3 a4 a5 a6 a7 a8 a9 => tv i a1 a3 a5 a7
    rw [run_qBody hL hpre (by rw [t23]; exact hlen j hj.le) (by rw [t24]; exact h24)
      (by rw [t28, List.length_append, hfl j hj.le]; simp only [List.length_drop, h28]; omega)
      (by rw [t30, length_rot _ _ (by omega)]; omega)]
    rw [t23, t24, t28, t30, List.drop_append_of_le_length hq, List.take_append_of_le_length hq,
      List.drop_drop, take_rot (by omega), rot_rot (by omega)]
    have e1 : (s 28).drop (j * L + L) ++ fl j ++ reg j =
        (s 28).drop ((j + 1) * L) ++ fl (j + 1) := by
      simp only [fl, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc, Nat.succ_mul]
    have e2 : rmacW K N (((s 28).drop (j * L)).take L) (s 24) (((s 30).drop (j * L)).take L) =
        reg (j + 1) := rfl
    rw [e1, e2, ← Nat.succ_mul]
    funext i
    simp only [t, G, Function.update_apply]
    split_ifs <;> first | rfl | (subst_vars; first | contradiction | simp_all))
  simp only [inner, run_seq, hloop, h31]
  have gv : ∀ i : Fin 40, i ≠ 23 → i ≠ 28 → i ≠ 30 → G n i = s i := fun i a b c => by
    simp [G, a, b, c]
  have g23 : G n 23 = reg n := by simp [G]
  have g28 : G n 28 = fl n := by
    simp [G, List.drop_eq_nil_of_le (show (s 28).length ≤ n * L by rw [h28])]
  have hfn : fl n = reg 0 ++ (List.range (n - 1)).flatMap (fun c => reg (c + 1)) := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [fl, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.add_sub_cancel]
  rw [run_swapG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (G n)
    (by rw [gv 27 (by decide) (by decide) (by decide), h.h27])
    (by rw [gv 18 (by decide) (by decide) (by decide), h.h18])
    (by rw [gv 26 (by decide) (by decide) (by decide), h26, g23, hlen n le_rfl])
    (by rw [gv 26 (by decide) (by decide) (by decide), h26, g28, hfl n le_rfl];
        exact Nat.le_mul_of_pos_left L hn),
    gv 26 (by decide) (by decide) (by decide), h26, g23, g28]
  have l0 : (reg 0).length = L := hlen 0 (Nat.zero_le _)
  rw [hfn, List.drop_left' l0, List.take_left' l0, List.drop_eq_nil_of_le (by rw [hlen n le_rfl]),
    List.nil_append]
  have e3 : (List.range (n - 1)).flatMap (fun c => reg (c + 1)) ++ reg n =
      iRes K N L n (s 24) (s 28) (s 30) := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [iRes, Nat.add_sub_cancel, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    rfl
  have d4 : (reg n).take L = reg n := List.take_of_length_le (by rw [hlen n le_rfl])
  rw [d4, e3]
  funext i
  simp only [G, Function.update_apply]
  split_ifs <;> first | rfl | (subst_vars; first | contradiction | simp_all [reg, iReg])

theorem length_rot' (j : ℕ) (l : List Bool) : (rot j l).length = l.length := by
  simp only [rot, List.length_append, List.length_drop, List.length_take]; omega

theorem length_iRes {K N L n : ℕ} (hK : 0 < K) (hN : 0 < N) (hL : N * K = L) {A q Ms : List Bool}
    (hq : n * L ≤ q.length) (hM : n * L ≤ Ms.length) : (iRes K N L n A q Ms).length = n * L := by
  refine flatMap_range_len fun c hc => ?_
  have h1 : (c + 1) * L ≤ q.length := le_trans (Nat.mul_le_mul_right L hc) hq
  have h2 : (c + 1) * L ≤ Ms.length := le_trans (Nat.mul_le_mul_right L hc) hM
  have := length_rmacW hK hN (v := blkW L c q) (A := A) (Bw := blkW L c Ms)
    (by rw [length_blkW h1, hL]) (by rw [length_blkW h2, hL])
  rw [hL] at this; exact this

/-- The queue after `a` rounds of the outer loop. -/
def oY (K N L n : ℕ) (X M q : List Bool) : ℕ → List Bool
  | 0 => q
  | a + 1 => iRes K N L n (blkW L a X) (oY K N L n X M q a) (rot (a * (n * L)) M)

theorem run_outer {K N L n m : ℕ} (hL : N * K = L) {s : Store 40} (h : QPre K N s) (hn : 0 < n)
    (hm : 0 < m) (h23 : (s 23).length = L) (h24 : s 24 = List.replicate L false)
    (h28 : (s 28).length = n * L) (h29 : (s 29).length = m * L)
    (h30 : (s 30).length = m * (n * L)) (h31 : (s 31).length = n) (h32 : s 32 = [])
    (h33 : (s 33).length = m) (h34 : s 34 = []) :
    run outer s = Function.update s 28 (oY K N L n (s 29) (s 30) (s 28) m) := by
  have hK := h.hK
  have hN := h.hN
  have h26 : (s 26).length = L := hL ▸ h.h26
  set Y := oY K N L n (s 29) (s 30) (s 28) with hY
  have hYl : ∀ a, (Y a).length = n * L := by
    intro a
    induction a with
    | zero => exact h28
    | succ a ih =>
      have hM : n * L ≤ (rot (a * (n * L)) (s 30)).length := by
        rw [length_rot', h30]; exact Nat.le_mul_of_pos_left _ hm
      exact length_iRes hK hN hL (by rw [ih]) hM
  let G : ℕ → Store 40 := fun a => Function.update (Function.update (Function.update s
    28 (Y a)) 29 (rot (a * L) (s 29))) 30 (rot (a * (n * L)) (s 30))
  have hG0 : G 0 = s := by
    funext i
    simp only [G, Nat.zero_mul, rot_zero, hY, oY, Function.update_apply]
    split_ifs <;> first | rfl | (subst_vars; rfl)
  have hloop := run_cloop 34 33 oBody G s hG0 (by rw [h33]; simp [G, h34]) (by
    rw [h33]
    intro a ha w
    have haL : a * L + L ≤ m * L := by
      have := Nat.mul_le_mul_right L (show a + 1 ≤ m by omega); rw [Nat.succ_mul] at this
      exact this
    set t := Function.update (G a) 34 w
    have tv : ∀ i : Fin 40, i ≠ 28 → i ≠ 29 → i ≠ 30 → i ≠ 34 → t i = s i := fun i a1 b c d => by
      simp [t, G, a1, b, c, d]
    have t29 : t 29 = rot (a * L) (s 29) := by simp [t, G]
    simp only [oBody, run_seqs_cons, run_seqs_nil]
    rw [run_loadG (by decide) (by decide) (by decide) t
      (by rw [tv 27 (by decide) (by decide) (by decide) (by decide), h.h27])
      (by rw [tv 26 (by decide) (by decide) (by decide) (by decide),
        tv 24 (by decide) (by decide) (by decide) (by decide), h26, h24]; simp)
      (by rw [tv 26 (by decide) (by decide) (by decide) (by decide), t29, length_rot', h26, h29];
          exact Nat.le_mul_of_pos_left L hm),
      tv 26 (by decide) (by decide) (by decide) (by decide),
      tv 24 (by decide) (by decide) (by decide) (by decide), h26, h24, t29,
      take_rot (by rw [h29]; omega), rot_rot (by rw [h29]; omega)]
    have d0 : (List.replicate L false).drop L = [] := by simp
    rw [d0, List.nil_append]
    set t1 := Function.update (Function.update t 24 (((s 29).drop (a * L)).take L)) 29
      (rot (a * L + L) (s 29))
    have v1 : ∀ i : Fin 40, i ≠ 24 → i ≠ 28 → i ≠ 29 → i ≠ 30 → i ≠ 34 → t1 i = s i :=
      fun i a1 b c d e => by simp [t1, a1, c, tv i b c d e]
    have hpre : QPre K N t1 := h.congr fun i a1 a2 a3 a4 a5 a6 a7 a8 a9 => v1 i a2 a3 a4 a5 a9
    have t1_28 : t1 28 = Y a := by simp [t1, t, G]
    have t1_30 : t1 30 = rot (a * (n * L)) (s 30) := by simp [t1, t, G]
    have t1_24 : t1 24 = blkW L a (s 29) := by simp [t1, blkW]
    have hrr : a * (n * L) + n * L ≤ (s 30).length := by
      have := Nat.mul_le_mul_right (n * L) (show a + 1 ≤ m by omega)
      rw [Nat.succ_mul] at this; rw [h30]; exact this
    rw [run_inner hL hpre hn (by rw [v1 23 (by decide) (by decide) (by decide) (by decide)
        (by decide), h23])
      (by rw [t1_24]; exact length_blkW (by rw [h29]; rw [Nat.succ_mul]; omega))
      (by rw [t1_28, hYl]) (by rw [t1_30, length_rot', h30]; exact Nat.le_mul_of_pos_left _ hm)
      (by rw [v1 31 (by decide) (by decide) (by decide) (by decide) (by decide), h31])
      (by rw [v1 32 (by decide) (by decide) (by decide) (by decide) (by decide), h32]),
      t1_24, t1_28, t1_30, rot_rot hrr]
    have e1 : iRes K N L n (blkW L a (s 29)) (Y a) (rot (a * (n * L)) (s 30)) = Y (a + 1) := rfl
    rw [e1]
    funext i
    simp only [run_setZero, t1, t, G, Function.update_apply]
    split_ifs <;> first | rfl | (subst_vars; first | contradiction | (simp_all [blkW, Nat.succ_mul] <;> omega)))
  rw [outer, hloop, h33]
  funext i
  simp only [G, Function.update_apply, ← h29, ← h30, rot_length]
  split_ifs <;> first | rfl | (subst_vars; first | contradiction | simp_all)

/-! ### Values -/

theorem blkW_flatMap {L : ℕ} {f : ℕ → List Bool} : ∀ {n c : ℕ}, (∀ j < n, (f j).length = L) →
    c < n → blkW L c ((List.range n).flatMap f) = f c
  | n + 1, c, hf, hc => by
    rw [List.range_succ, List.flatMap_append, blkW]
    have hl : ((List.range n).flatMap f).length = n * L := flatMap_range_len fun j hj => hf j (by omega)
    rcases Nat.lt_or_ge c n with h | h
    · have hle : c * L + L ≤ n * L := by
        have := Nat.mul_le_mul_right L (show c + 1 ≤ n by omega)
        rw [Nat.succ_mul] at this; exact this
      rw [List.drop_append_of_le_length (by rw [hl]; omega),
        List.take_append_of_le_length (by rw [List.length_drop, hl]; omega)]
      exact blkW_flatMap (fun j hj => hf j (by omega)) h
    · have hc' : c = n := by omega
      subst hc'
      rw [List.drop_append_of_le_length (by omega), ← hl, List.drop_length, List.nil_append]
      simp [List.take_of_length_le (le_of_eq (hf c (by omega)))]

theorem decW_rmacW {K N : ℕ} (hK : 0 < K) (hN : 0 < N) {v A Bw : List Bool}
    (hv : v.length = N * K) (hB : Bw.length = N * K) :
    decW N K (rmacW K N v A Bw) = decW N K v + decW N K A * decW N K Bw := by
  refine SigabaNeo.Lattices.Algo.NegaG.ext_coefG fun i hi => ?_
  rw [coefG_decW _ hi, rmacW, rwords_final hK hN A Bw v hv hB hi]

theorem blkW_rot {L j c : ℕ} {M : List Bool} (h : j + c * L + L ≤ M.length) :
    blkW L c (rot j M) = (M.drop (j + c * L)).take L := by
  have h1 : c * L ≤ (M.drop j).length := by simp; omega
  have h2 : L ≤ ((M.drop j).drop (c * L)).length := by simp; omega
  simp only [blkW, rot]
  rw [List.drop_append_of_le_length h1, List.take_append_of_le_length h2, List.drop_drop]

/-- **The value of the outer loop**: ring element `c` of the queue gains `Σ_a x_a M_{a c}`. -/
theorem decW_oY {K N L n m : ℕ} (hK : 0 < K) (hN : 0 < N) (hL : N * K = L)
    {X M q : List Bool} (hq : q.length = n * L) (hX : X.length = m * L)
    (hM : M.length = m * (n * L)) {c : ℕ} (hc : c < n) :
    ∀ a ≤ m, (oY K N L n X M q a).length = n * L ∧
      decW N K (blkW L c (oY K N L n X M q a)) = decW N K (blkW L c q) +
        ∑ a' ∈ Finset.range a, decW N K (blkW L a' X) * decW N K (blkW L (a' * n + c) M)
  | 0, _ => ⟨hq, by simp [oY]⟩
  | a + 1, ha => by
    obtain ⟨hl, ih⟩ := decW_oY hK hN hL hq hX hM hc a (by omega)
    have hrl : (rot (a * (n * L)) M).length = m * (n * L) := by rw [length_rot', hM]
    have hnm : n * L ≤ m * (n * L) := Nat.le_mul_of_pos_left _ (by omega)
    have hlen : ∀ j < n, (rmacW K N (blkW L j (oY K N L n X M q a)) (blkW L a X)
        (blkW L j (rot (a * (n * L)) M))).length = L := fun j hj => by
      have h1 : (j + 1) * L ≤ (oY K N L n X M q a).length :=
        hl ▸ Nat.mul_le_mul_right L hj
      have h2 : (j + 1) * L ≤ (rot (a * (n * L)) M).length :=
        le_trans (Nat.mul_le_mul_right L hj) (hrl ▸ hnm)
      have := length_rmacW hK hN (v := blkW L j (oY K N L n X M q a)) (A := blkW L a X)
        (Bw := blkW L j (rot (a * (n * L)) M)) (by rw [length_blkW h1, hL]) (by rw [length_blkW h2, hL])
      rw [hL] at this; exact this
    refine ⟨?_, ?_⟩
    · rw [oY]; exact length_iRes hK hN hL (by rw [hl]) (by rw [hrl]; exact hnm)
    · rw [oY, iRes, blkW_flatMap hlen hc, Finset.sum_range_succ, ← add_assoc, ← ih]
      have h1 : (c + 1) * L ≤ (oY K N L n X M q a).length := hl ▸ Nat.mul_le_mul_right L hc
      have hmn : a * (n * L) + c * L + L ≤ M.length := by
        rw [hM]
        have e : a * (n * L) + c * L + L = (a * n + c + 1) * L := by ring
        rw [e]
        have : a * n + c + 1 ≤ m * n := by nlinarith
        calc (a * n + c + 1) * L ≤ (m * n) * L := Nat.mul_le_mul_right L this
          _ = m * (n * L) := by ring
      rw [decW_rmacW hK hN (by rw [length_blkW h1, hL])
        (by rw [length_blkW (by rw [hrl]; exact le_trans (Nat.mul_le_mul_right L hc) hnm), hL])]
      congr 2
      rw [blkW_rot hmn, blkW]
      congr 2
      ring

/-! ### Running time -/

/-- The steps of one round of the inner loop. -/
def cQ (M K N L : ℕ) : ℕ :=
  (2 * M + 4 + L * (12 * M + 21)) + (2 * M + 4 + L * (6 * M + 12)) + cRmac M K N +
    (2 * M + 3) + (2 * M + 3)

/-- The steps of the inner loop. -/
def cI (M K N L n : ℕ) : ℕ := 2 * M + 4 + n * (2 * M + 4 + cQ M K N L) + (2 * M + 4 + L * (12 * M + 21))

/-- The steps of the outer loop. -/
def cO (M K N L n m : ℕ) : ℕ :=
  2 * M + 4 + m * (2 * M + 4 + ((2 * M + 4 + L * (6 * M + 12)) + cI M K N L n + (2 * M + 3)))

theorem noGrow_outer : outer.NoGrow := rfl
theorem coinFree_outer : outer.CoinFree := rfl

theorem cnt_qBody (M : ℕ) {K N L : ℕ} (hK : 0 < K) (hN : 0 < N) (hL : 0 < L) (t : Store 40)
    (h26 : (t 26).length = L) (h11 : (t 11).length = K) (h20 : (t 20).length = N) :
    cnt M qBody t = cQ M K N L := by
  have ps : ∀ i : Fin 40, i = 11 ∨ i = 20 ∨ i = 26 →
      (swapG 27 26 28 23 18 : Prog 40).Preserves i ∧ (loadG 27 26 25 30 : Prog 40).Preserves i := by
    intro i hi; rcases hi with rfl | rfl | rfl <;>
      exact ⟨preserves_of_preservesB rfl, preserves_of_preservesB rfl⟩
  set t1 := run (swapG 27 26 28 23 18) t
  set t2 := run (loadG 27 26 25 30) t1
  have e1 : ∀ i : Fin 40, i = 11 ∨ i = 20 ∨ i = 26 → t2 i = t i := fun i hi =>
    (run_eq_of_preserves (loadG 27 26 25 30 : Prog 40) rfl (ps i hi).2 t1).trans
      (run_eq_of_preserves (swapG 27 26 28 23 18 : Prog 40) rfl (ps i hi).1 t)
  have e1' : t1 26 = t 26 := run_eq_of_preserves (swapG 27 26 28 23 18 : Prog 40) rfl
    (preserves_of_preservesB rfl) t
  simp only [qBody, seqs, cnt]
  rw [cnt_swapG M _ _ _ _ _ t (by omega), cnt_loadG M _ _ _ _ t1 (by rw [e1', h26]; exact hL),
    e1', h26, cnt_rmac M hK hN (by rw [show run (loadG 27 26 25 30) (run (swapG 27 26 28 23 18) t) 11
      = t2 11 from rfl, e1 11 (by simp), h11]) (by rw [show run (loadG 27 26 25 30)
      (run (swapG 27 26 28 23 18) t) 20 = t2 20 from rfl, e1 20 (by simp), h20])]
  simp only [setZero, cnt, Prim.pad, cQ]
  ring

theorem cnt_inner (M : ℕ) {K N L n : ℕ} (hK : 0 < K) (hN : 0 < N) (hL : 0 < L) (hn : 0 < n)
    (t : Store 40) (h26 : (t 26).length = L) (h11 : (t 11).length = K) (h20 : (t 20).length = N)
    (h31 : (t 31).length = n) : cnt M inner t = cI M K N L n := by
  let Q : Store 40 → Prop := fun u => (u 26).length = L ∧ (u 11).length = K ∧ (u 20).length = N
  have pq : ∀ i : Fin 40, i = 11 ∨ i = 20 ∨ i = 26 → qBody.Preserves i := by
    intro i hi; rcases hi with rfl | rfl | rfl <;> exact preserves_of_preservesB rfl
  have hQ : ∀ u, Q u → Q (roundStep 32 qBody u) := by
    intro u hu
    simp only [Q, roundStep]
    rw [run_eq_of_preserves qBody rfl (pq 26 (by simp)), run_eq_of_preserves qBody rfl (pq 11 (by simp)),
      run_eq_of_preserves qBody rfl (pq 20 (by simp))]
    simpa [Tape.tailAt, Function.update_apply] using hu
  have hc := cnt_cloop_pos M 32 31 qBody Q (cQ M K N L) hQ (fun u hu => cnt_qBody M hK hN hL _
    (by simpa [Tape.tailAt, Function.update_apply] using hu.1)
    (by simpa [Tape.tailAt, Function.update_apply] using hu.2.1)
    (by simpa [Tape.tailAt, Function.update_apply] using hu.2.2)) t
    (by simp [Q, Function.update_apply, h26, h11, h20]) (by omega)
  have e26 : run (cloop 32 31 qBody) t 26 = t 26 :=
    run_eq_of_preserves (cloop 32 31 qBody) rfl (preserves_of_preservesB rfl) t
  simp only [inner, cnt]
  rw [hc, h31, cnt_swapG M _ _ _ _ _ _ (by rw [e26, h26]; exact hL), e26, h26, cI]

theorem cnt_outer (M : ℕ) {K N L n m : ℕ} (hK : 0 < K) (hN : 0 < N) (hL : 0 < L) (hn : 0 < n)
    (hm : 0 < m) (t : Store 40) (h26 : (t 26).length = L) (h11 : (t 11).length = K)
    (h20 : (t 20).length = N) (h31 : (t 31).length = n) (h33 : (t 33).length = m) :
    cnt M outer t = cO M K N L n m := by
  let Q : Store 40 → Prop := fun u => (u 26).length = L ∧ (u 11).length = K ∧
    (u 20).length = N ∧ (u 31).length = n
  have po : ∀ i : Fin 40, i = 11 ∨ i = 20 ∨ i = 26 ∨ i = 31 → oBody.Preserves i := by
    intro i hi; rcases hi with rfl | rfl | rfl | rfl <;> exact preserves_of_preservesB rfl
  have hQ : ∀ u, Q u → Q (roundStep 34 oBody u) := by
    intro u hu
    simp only [Q, roundStep]
    rw [run_eq_of_preserves oBody rfl (po 26 (by simp)), run_eq_of_preserves oBody rfl (po 11 (by simp)),
      run_eq_of_preserves oBody rfl (po 20 (by simp)), run_eq_of_preserves oBody rfl (po 31 (by simp))]
    simpa [Tape.tailAt, Function.update_apply] using hu
  have hb : ∀ u, Q u → cnt M oBody (Tape.tailAt 34 u) =
      (2 * M + 4 + L * (6 * M + 12)) + cI M K N L n + (2 * M + 3) := by
    intro u hu
    have v : ∀ i : Fin 40, i = 11 ∨ i = 20 ∨ i = 26 ∨ i = 31 →
        run (loadG 27 26 24 29) (Tape.tailAt 34 u) i = u i := by
      intro i hi
      rw [run_eq_of_preserves (loadG 27 26 24 29 : Prog 40) rfl (by
        rcases hi with rfl | rfl | rfl | rfl <;> exact preserves_of_preservesB rfl)]
      rcases hi with rfl | rfl | rfl | rfl <;> simp [Tape.tailAt, Function.update_apply]
    simp only [oBody, seqs, cnt]
    rw [cnt_loadG M _ _ _ _ _ (by simp [Tape.tailAt, Function.update_apply, hu.1]; omega),
      cnt_inner M hK hN hL hn _ (by rw [v 26 (by simp), hu.1]) (by rw [v 11 (by simp), hu.2.1])
        (by rw [v 20 (by simp), hu.2.2.1]) (by rw [v 31 (by simp), hu.2.2.2])]
    simp [setZero, cnt, Prim.pad, Tape.tailAt, Function.update_apply, hu.1]
    ring
  have hc := cnt_cloop_pos M 34 33 oBody Q _ hQ hb t
    (by simp [Q, Function.update_apply, h26, h11, h20, h31]) (by omega)
  rw [outer, hc, h33, cO]

end SigabaNeo.ComponentMachines.RingArithmetic
