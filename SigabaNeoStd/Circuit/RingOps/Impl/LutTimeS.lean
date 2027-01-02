import SigabaNeoStd.Circuit.RingOps.Impl.LutTime
import SigabaNeoStd.Circuit.RingOps.Impl.LutRunS

/-!
# Charged costs of the setup of `LutCoefs`

The setup is charged at `M = 0` (`cnt 0`), which with `exactTime_le_grow` bounds its time.
-/

namespace SigabaNeo.Circuit.RingOps.LutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic SigabaNeo.ComponentMachines.RingArithmetic.MatLoops

theorem cnt_cloop_cst {k : ℕ} (M : ℕ) (C W : Fin k) (body : Prog k) (hc : body.CoinFree) {R : ℕ}
    (hR : ∀ t, cnt M body t = R) (s : Tape.Store k) :
    cnt M (cloop C W body) s = cLp M (s W).length R :=
  cnt_cloop_pres M C W body hc (fun _ => False) (fun _ h => h.elim) id R s (fun t _ => hR t) s
    (fun _ h => h.elim)

theorem cnt_dropBy {k : ℕ} (M : ℕ) (x y c : Fin k) (s : Tape.Store k) :
    cnt M (dropBy x y c) s = cLp M (s y).length (2 * M + 3) :=
  cnt_cloop_cst M c y (.prim (.tail x)) rfl (fun _ => rfl) s

theorem bitsVal_true_rep (b : ℕ) : bitsVal (true :: List.replicate b false) = 2 ^ b := by
  simp [bitsVal, bitsVal_replicate_false]

set_option maxHeartbeats 2000000 in
/-- The charged time of the unary words. -/
theorem cnt_setU_le (s : Tape.Store 68) {N K b E : ℕ}
    (h0 : s pN = Component.bitsBE (Nat.size N) N) (h1 : s pK = Component.bitsBE (Nat.size K) K)
    (h2 : s pb = Component.bitsBE (Nat.size b) b) (h3 : s pE = Component.bitsBE (Nat.size E) E)
    (h6 : s tRem = []) (h7 : s tUc = []) (h8 : s tUt = []) (h9 : s tUN = []) (h10 : s tUK = [])
    (h11 : s tUb = []) (h12 : s tUE = []) (h13 : s tUW = []) (h14 : s tU2N = [])
    (h15 : s tUD = []) (h19 : s tM2 = []) (h36 : s tCl = []) (h63 : s tYd = [])
    (h64 : s tDw = []) (h65 : s tWb = []) :
    cnt 0 setU s ≤ 20 * (Nat.size N + N + 1) + (20 * (Nat.size K + K + 1) +
      (20 * (Nat.size b + b + 1) + (20 * (Nat.size E + E + 1) + (3 + (5 + (5 + (5 +
      (cLp 0 b 5 + (20 * (b + 1 + 2 ^ b + 1) + (20 * (Nat.size N + 2 + 2 * N + 1) + (3 +
      (cLp 0 b 3 + (3 + (3 + 20 * (Nat.size N + 2 + 2 * N + 1))))))))))))))) := by
  simp only [setU, seqs, cnt_seq]
  rw [run_unaryB (src := pN) (rem := tRem) (cnt := tUc) (dst := tUN) (tmp := tUt) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    h6 h7 h9 h8]
  rw [run_unaryB (src := pK) (rem := tRem) (cnt := tUc) (dst := tUK) (tmp := tUt) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (by simp [h6]) (by simp [h7]) (by simp [h10]) (by simp [h8])]
  rw [run_unaryB (src := pb) (rem := tRem) (cnt := tUc) (dst := tUb) (tmp := tUt) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (by simp [h6]) (by simp [h7]) (by simp [h11]) (by simp [h8])]
  rw [run_unaryB (src := pE) (rem := tRem) (cnt := tUc) (dst := tUE) (tmp := tUt) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (by simp [h6]) (by simp [h7]) (by simp [h12]) (by simp [h8])]
  simp only [run_copy, run_prim, Prim.apply]
  rw [run_cloop_snoc tCl tUb tWb false (by decide) _ (by simp [h36])]
  rw [run_unaryB (src := tWb) (rem := tRem) (cnt := tUc) (dst := tUW) (tmp := tUt) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (by simp [h6]) (by simp [h7]) (by simp [h13]) (by simp [h8])]
  rw [run_unaryB (src := tM2) (rem := tRem) (cnt := tUc) (dst := tU2N) (tmp := tUt) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (by simp [h6]) (by simp [h7]) (by simp [h14]) (by simp [h8])]
  rw [run_dropBy tYd tUb tCl (by decide)]
  have em' : false :: (Component.bitsBE (Nat.size N) N ++ [false]) = Component.bitsBE (Nat.size N + 2) (2 * N) := by
    rw [← List.cons_append]; exact m2w_eq N
  have hlt : 2 * N < 2 ^ (Nat.size N + 2) := by
    have := Nat.lt_size_self N
    have e : 2 ^ (Nat.size N + 2) = 4 * 2 ^ Nat.size N := by ring
    omega
  have hD : ∀ m, bitsVal ((Component.bitsBE (Nat.size N + 2) (2 * N)).take m) ≤ 2 * N := by
    intro m
    by_cases hm : m ≤ Nat.size N + 2
    · rw [bitsVal_take_bitsBE hlt hm]; exact Nat.div_le_self _ _
    · rw [List.take_of_length_le (by simp; omega), bitsVal_bitsBE_of_lt' hlt]
  gcongr
  · exact (cnt_unaryB_le (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) _ h6 h7 h9 h8 0).trans
      (by simp [h0, Component.length_bitsBE, bitsVal_bitsBE_size])
  · exact (cnt_unaryB_le (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) _ (by simp [h6]) (by simp [h7])
      (by simp [h10]) (by simp [h8]) 0).trans
      (by simp [h1, Component.length_bitsBE, bitsVal_bitsBE_size])
  · exact (cnt_unaryB_le (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) _ (by simp [h6]) (by simp [h7])
      (by simp [h11]) (by simp [h8]) 0).trans
      (by simp [h2, Component.length_bitsBE, bitsVal_bitsBE_size])
  · exact (cnt_unaryB_le (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) _ (by simp [h6]) (by simp [h7])
      (by simp [h12]) (by simp [h8]) 0).trans
      (by simp [h3, Component.length_bitsBE, bitsVal_bitsBE_size])
  · simp [cnt]
  · simp [cnt]
  · simp [cnt]
  · simp [cnt]
  · rw [cnt_cloop_cst 0 tCl tUb (.prim (.snoc tWb false)) (by rfl) (R := 5) (fun _ => rfl)]
    simp [Function.update_apply, h2, bitsVal_bitsBE_size]
  · exact (cnt_unaryB_le (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) _ (by simp [h6]) (by simp [h7])
      (by simp [h13]) (by simp [h8]) 0).trans
      (by simp [h65, bitsVal_true_rep, bitsVal_bitsBE_size, h2])
  · exact (cnt_unaryB_le (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) _ (by simp [h6]) (by simp [h7])
      (by simp [h14]) (by simp [h8]) 0).trans
      (by simp [h19, h0, em', bitsVal_bitsBE_of_lt' hlt, Component.length_bitsBE])
  · simp [cnt]
  · rw [cnt_dropBy]
    simp [Function.update_apply, h2, bitsVal_bitsBE_size]
  · simp [cnt]
  · simp [cnt]
  · refine (cnt_unaryB_le (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) _ (by simp [h6]) (by simp [h7])
      (by simp [h15]) (by simp [h8]) 0).trans ?_
    simp [h19, h0, h2, h63, h64, em', Component.length_bitsBE, carryOp_takeOp'_take', bitsVal_bitsBE_size]
    have := hD (Nat.size N + 2 - b)
    omega

theorem cnt_rep_le {k : ℕ} {A B C D : Fin k} (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D)
    (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D) (b : Bool) (s : Tape.Store k) (hC : s C = []) :
    cnt 0 (rep A B C D b) s ≤ 2 + (s A).length * (9 + 9 * (s B).length) := by
  rw [cnt_rep hAB hAC hAD hBC hBD hCD b 0 s hC]
  split_ifs <;> nlinarith

set_option maxHeartbeats 1000000 in
/-- The charged time of the templates and registers. -/
theorem cnt_setW_le (X : Tape.Store 68) {b : ℕ} (hUb : X tUb = List.replicate b true) :
    cnt 0 setW X ≤ 300 + cLp 0 b 3 := by
  simp only [setW, seqs, cnt_seq, cnt_dropBy]
  simp [cnt, setZero, run_prim, Prim.apply, Function.update_apply, hUb]
  omega

set_option maxHeartbeats 1000000 in
/-- The charged time of the zero words. -/
theorem cnt_setZ_le (X : Tape.Store 68) {N K W w : ℕ}
    (hUN : (X tUN).length = N) (hUK : (X tUK).length = K) (hUW : (X tUW).length = W)
    (hTw : (X tTw).length = w) (hTa : (X tTa).length = K + 1)
    (hS1 : X tS1 = []) (hS2 : X tS2 = []) (hQz : X tQz = []) (hTE : X tTE = [])
    (hTA : X tTA = []) (hCl : X tCl = []) :
    cnt 0 setZ X ≤ 3 + ((2 + N * (9 + 9 * K)) + (3 + ((2 + W * (9 + 9 * (N * K))) + (3 + (3 +
      ((2 + W * (9 + 9 * w)) + (3 + ((2 + W * (9 + 9 * (K + 1))) + (3 + 3))))))))) := by
  simp only [setZ, seqs, cnt_seq, run_copy]
  rw [run_rep (A := tS2) (B := tUK) (C := tCl) (D := tS1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) false _ (by simp [hCl])]
  rw [run_rep (A := tS2) (B := tS1) (C := tCl) (D := tQz) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) false _ (by simp [hCl])]
  rw [run_rep (A := tS2) (B := tTw) (C := tCl) (D := tTE) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) false _ (by simp [hCl])]
  rw [run_rep (A := tS2) (B := tTa) (C := tCl) (D := tTA) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) false _ (by simp [hCl])]
  gcongr
  · simp [cnt]
  · refine (cnt_rep_le (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      false _ (by simp [hCl])).trans ?_
    simp [hUN, hUK]
  · simp [cnt]
  · refine (cnt_rep_le (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      false _ (by simp [hCl])).trans ?_
    simp [hUN, hUK, hUW, hS1]
  · simp [cnt]
  · simp [cnt]
  · refine (cnt_rep_le (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      false _ (by simp [hCl])).trans ?_
    simp [hUW, hTw]
  · simp [cnt]
  · refine (cnt_rep_le (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      false _ (by simp [hCl])).trans ?_
    simp [hUW, hTa]
  · simp [cnt]
  · simp [cnt]

end SigabaNeo.Circuit.RingOps.LutTM
