import PE.ExpLUT.Impl.LutRunE

/-!
# The setup of the `LutCoefs` program

`run_setU`: the unary words of the parameters, `2N`, `W = 2^b` and `D = 2N / W`.
-/

namespace AdvancedCryptography.ExpLUT.Arch.LutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTArith

theorem bitsVal_append : ∀ a b : List Bool, bitsVal (a ++ b) = bitsVal a * 2 ^ b.length + bitsVal b
  | [], b => by simp [bitsVal]
  | x :: a, b => by
    simp only [List.cons_append, bitsVal, List.length_append, bitsVal_append a b, pow_add]
    ring

theorem bitsVal_take_bitsBE {w x m : ℕ} (hx : x < 2 ^ w) (hm : m ≤ w) :
    bitsVal ((Component.bitsBE w x).take m) = x / 2 ^ (w - m) := by
  have h := bitsVal_append ((Component.bitsBE w x).take m) ((Component.bitsBE w x).drop m)
  rw [List.take_append_drop, bitsVal_bitsBE_of_lt' hx, List.length_drop, Component.length_bitsBE] at h
  have hl := bitsVal_lt ((Component.bitsBE w x).drop m)
  rw [List.length_drop, Component.length_bitsBE] at hl
  calc bitsVal ((Component.bitsBE w x).take m)
      = (bitsVal ((Component.bitsBE w x).take m) * 2 ^ (w - m) + bitsVal ((Component.bitsBE w x).drop m)) /
          2 ^ (w - m) := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hl,
          Nat.zero_add]
    _ = x / 2 ^ (w - m) := by rw [← h]

theorem bitsVal_bitsBE_size (p : ℕ) : bitsVal (Component.bitsBE (Nat.size p) p) = p :=
  bitsVal_bitsBE_of_lt' (Nat.lt_size_self p)

/-- The word of `2N` on `size N + 2` bits. -/
theorem m2w_eq (N : ℕ) :
    (false :: Component.bitsBE (Nat.size N) N) ++ [false] = Component.bitsBE (Nat.size N + 2) (2 * N) := by
  refine bitsBE_eq_of (by simp) ?_
  rw [bitsVal_append_one]
  simp [bitsVal, bitsVal_bitsBE_size]

theorem carryOp_takeOp'_take' : ∀ (xs ys : List Bool), xs.length ≤ ys.length →
    (carryOp takeOp' xs ys).2 = ys.take xs.length
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [carryOp, takeOp', List.headD_cons, List.tail_cons, List.length_cons,
      List.take_succ_cons]
    rw [carryOp_takeOp'_take' xs ys (by simpa using h)]

theorem run_cloop_snoc {k : ℕ} (C W x : Fin k) (b : Bool) (hCx : C ≠ x) (s : Tape.Store k)
    (hC : s C = []) :
    run (cloop C W (.prim (.snoc x b))) s =
      Function.update s x (s x ++ List.replicate (s W).length b) := by
  let G : ℕ → Tape.Store k := fun j => Function.update s x (s x ++ List.replicate j b)
  refine run_cloop C W _ G s (by simp [G]) (by simp [G, Function.update_of_ne hCx, hC]) ?_
  intro j _ w
  simp only [run_prim, Prim.apply, G]
  rw [Function.update_of_ne hCx.symm, Function.update_self, Function.update_comm hCx.symm,
    Function.update_idem]
  rw [List.replicate_succ', ← List.append_assoc, Function.update_comm hCx]

/-- The setup of the unary words. -/
theorem run_setU (s : Tape.Store 68) {N K b E : ℕ}
    (h0 : s pN = Component.bitsBE (Nat.size N) N) (h1 : s pK = Component.bitsBE (Nat.size K) K)
    (h2 : s pb = Component.bitsBE (Nat.size b) b) (h3 : s pE = Component.bitsBE (Nat.size E) E)
    (h6 : s tRem = []) (h7 : s tUc = []) (h8 : s tUt = []) (h9 : s tUN = []) (h10 : s tUK = [])
    (h11 : s tUb = []) (h12 : s tUE = []) (h13 : s tUW = []) (h14 : s tU2N = [])
    (h15 : s tUD = []) (h19 : s tM2 = []) (h36 : s tCl = []) (h63 : s tYd = [])
    (h64 : s tDw = []) (h65 : s tWb = []) :
    run setU s = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update s
      tUN (List.replicate N true)) tUK (List.replicate K true)) tUb (List.replicate b true))
      tUE (List.replicate E true)) tM2 (Component.bitsBE (Nat.size N + 2) (2 * N)))
      tWb (true :: List.replicate b false)) tUW (List.replicate (2 ^ b) true))
      tU2N (List.replicate (2 * N) true))
      tYd ((Component.bitsBE (Nat.size N + 2) (2 * N)).drop b))
      tDw ((Component.bitsBE (Nat.size N + 2) (2 * N)).take (Nat.size N + 2 - b)))
      tUD (List.replicate (2 * N / 2 ^ b) true) := by
  simp only [setU, run_seqs_cons, run_seqs_nil]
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
  rw [run_unaryB (src := tDw) (rem := tRem) (cnt := tUc) (dst := tUD) (tmp := tUt) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (by simp [h6]) (by simp [h7]) (by simp [h15]) (by simp [h8])]
  have em : (false :: s pN) ++ [false] = Component.bitsBE (Nat.size N + 2) (2 * N) := by
    rw [h0]; exact m2w_eq N
  have hlt : 2 * N < 2 ^ (Nat.size N + 2) := by
    have := Nat.lt_size_self N
    have e : 2 ^ (Nat.size N + 2) = 4 * 2 ^ Nat.size N := by ring
    omega
  have eD : bitsVal ((Component.bitsBE (Nat.size N + 2) (2 * N)).take (Nat.size N + 2 - b)) =
      2 * N / 2 ^ b := by
    by_cases hb : b ≤ Nat.size N + 2
    · rw [bitsVal_take_bitsBE hlt (by omega), show Nat.size N + 2 - (Nat.size N + 2 - b) = b by omega]
    · rw [show Nat.size N + 2 - b = 0 by omega, List.take_zero]
      have : 2 ^ (Nat.size N + 2) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.div_eq_of_lt (by omega)]; rfl
  have eW : bitsVal (true :: List.replicate b false) = 2 ^ b := by
    simp [bitsVal, bitsVal_replicate_false]
  have em' : false :: (Component.bitsBE (Nat.size N) N ++ [false]) = Component.bitsBE (Nat.size N + 2) (2 * N) := by
    rw [← List.cons_append]; exact m2w_eq N
  have eD' : bitsVal ((Component.bitsBE (Nat.size N + 2) (2 * N)).take (Nat.size N + 1 + 1 - b)) =
      2 * N / 2 ^ b := eD
  funext t'
  fin_cases t' <;> simp [Function.update_apply, h0, h1, h2, h3, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h19, h36, h63, h64, h65, bitsVal_bitsBE_size, em, eW, eD,
    carryOp_takeOp'_take', bitsVal_bitsBE_of_lt' hlt, em', eD']

theorem carryOp_oneOp : ∀ xs ys : List Bool,
    (carryOp oneOp xs ys).2 = List.replicate xs.length true
  | [], _ => rfl
  | x :: xs, ys => by
    simp only [carryOp, oneOp, List.length_cons, List.replicate_succ]
    rw [carryOp_oneOp xs ys.tail]

theorem bitsBE_one_eq (n : ℕ) : List.replicate n false ++ [true] = Component.bitsBE (n + 1) 1 := by
  rw [bitsBE_succ_last]; simp [bitsBE_zero]

set_option maxHeartbeats 1000000 in
/-- The templates, binary words and registers. -/
theorem run_setW (X : Tape.Store 68) {N K b : ℕ}
    (h0 : X pN = Component.bitsBE (Nat.size N) N) (hUN : X tUN = List.replicate N true)
    (hUK : X tUK = List.replicate K true) (hUb : X tUb = List.replicate b true)
    (hM2 : X tM2 = Component.bitsBE (Nat.size N + 2) (2 * N)) :
    run setW X =
      Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update X tCl []) tUKb (List.replicate (K - b) true)) tTw (List.replicate (Nat.size N + 2) true)) tTa (List.replicate (K + 1) true)) tZw (Component.bitsBE (Nat.size N + 2) 0)) tONEw (Component.bitsBE (Nat.size N + 2) 1)) tNw (Component.bitsBE (Nat.size N + 2) N)) tKw (Component.bitsBE (Nat.size N + 2) 1)) tTOP (topM K)) tLOW (lowM K)) tONEK (oneM K)) tZf (false :: List.replicate N true)) tZT (List.replicate (N + 1) false)) tNK (Component.bitsBE (Nat.size N + 2) 0)) tTt (Component.bitsBE (Nat.size N + 2) 0)) tTN (List.replicate (Nat.size N + 2) false)) tO (List.replicate (Nat.size N + 2) false)) tPar (List.replicate (Nat.size N + 2) false)) tKa (List.replicate (Nat.size N + 2) false)) tNKs (List.replicate (Nat.size N + 2) false)) tEw (List.replicate (Nat.size N + 2) false)) tV (List.replicate (Nat.size N + 2) false)) tD1 (List.replicate (Nat.size N + 2) false)) tD2 (List.replicate (Nat.size N + 2) false)) tEH (Component.bitsBE (Nat.size N + 2) 0)) tAw (List.replicate (K + 1) false)) tAn (List.replicate (K + 1) false)) tDk (List.replicate (K + 1) false)) tP (List.replicate (K + 1) false)) tAH (wide K 0) := by
  simp only [setW, run_seqs_cons, run_seqs_nil, run_copy,
    run_dropBy tUKb tUb tCl (by decide), run_prim, Prim.apply, run_setZero]
  have eN : false :: false :: Component.bitsBE (Nat.size N) N = Component.bitsBE (Nat.size N + 2) N := by
    rw [bitsBE_succ, bitsBE_succ, Nat.testBit_eq_false_of_lt (Nat.lt_size_self N),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.lt_size_self N)
        (Nat.pow_le_pow_right (by omega) (by omega)))]
  have e1 : List.replicate (Nat.size N + 1) false ++ [true] = Component.bitsBE (Nat.size N + 2) 1 :=
    bitsBE_one_eq _
  have e1' : false :: (List.replicate (Nat.size N) false ++ [true]) = Component.bitsBE (Nat.size N + 2) 1 := by
    rw [← e1, List.replicate_succ, List.cons_append]
  have e2 : List.replicate K true ++ [true] = true :: List.replicate K true := by
    rw [← List.replicate_succ', List.replicate_succ]
  funext t'
  fin_cases t' <;> simp [Function.update_apply, h0, hUN, hUK, hUb, hM2, carryOp_oneOp, topM,
    lowM, oneM, bitsBE_zero, wide_zero, eN, e1, e1', e2, carryOp_zeroOp_snd, List.replicate_succ]

/-- The zero words and the copy of `L`. -/
theorem run_setZ (X : Tape.Store 68) {N K W w : ℕ}
    (hUN : (X tUN).length = N) (hUK : (X tUK).length = K) (hUW : (X tUW).length = W)
    (hTw : (X tTw).length = w) (hTa : (X tTa).length = K + 1)
    (hS1 : X tS1 = []) (hS2 : X tS2 = []) (hQz : X tQz = []) (hTE : X tTE = [])
    (hTA : X tTA = []) (hCl : X tCl = []) :
    run setZ X = Function.update (Function.update (Function.update (Function.update
      (Function.update X tQz (List.replicate (W * (N * K)) false))
      tQ (List.replicate (W * (N * K)) false)) tTE (List.replicate (W * w) false))
      tTA (List.replicate (W * (K + 1)) false)) tLc (X tL) := by
  simp only [setZ, run_seqs_cons, run_seqs_nil, run_copy]
  rw [run_rep (A := tS2) (B := tUK) (C := tCl) (D := tS1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) false _ (by simp [hCl])]
  rw [run_rep (A := tS2) (B := tS1) (C := tCl) (D := tQz) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) false _ (by simp [hCl])]
  rw [run_rep (A := tS2) (B := tTw) (C := tCl) (D := tTE) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) false _ (by simp [hCl])]
  rw [run_rep (A := tS2) (B := tTa) (C := tCl) (D := tTA) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) false _ (by simp [hCl])]
  simp only [run_clear]
  funext t'
  fin_cases t' <;> simp [Function.update_apply, hUN, hUK, hUW, hTw, hTa, hS1, hS2, hQz, hTE, hTA]

end AdvancedCryptography.ExpLUT.Arch.LutTM
