import SigabaNeoStd.Circuit.RingOps.Impl.LutRunT

/-!
# One element of the `LutCoefs` program, and the loop over the elements

`run_jBody`: `NK := −k mod 2N`, the sign word, the loop over the coefficients, and
`k := (1 + D) k mod 2N`. `run_mainLoop`: the loop over the `W` elements.
-/

namespace SigabaNeo.Circuit.RingOps.LutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic

section

variable {n N : ℕ}

theorem carryOp_sub_bitsBE {n a b : ℕ} (hb : b ≤ a) (ha : a < 2 ^ n) :
    (carryOp subBit (Component.bitsBE n a) (Component.bitsBE n b)).2 = Component.bitsBE n (a - b) := by
  refine bitsBE_eq_of (by simp) ?_
  rw [bitsVal_carryOp_sub_of_le (by simp), bitsVal_bitsBE_of_lt' ha,
    bitsVal_bitsBE_of_lt' (by omega)]
  rw [bitsVal_bitsBE_of_lt' ha, bitsVal_bitsBE_of_lt' (by omega)]; exact hb

/-- The loop `Ka := Ka + Kw mod 2N`, `|UD|` times. -/
theorem run_kaLoop (X : Tape.Store 68) {a0 kw d : ℕ} (h2N : 2 * N < 2 ^ n) (ha : a0 < 2 * N)
    (hkw : kw < 2 * N) (hUD : (X tUD).length = d) (hCl : X tCl = []) (hDp : X tDp = [])
    (hKa : X tKa = Component.bitsBE (n + 1) a0) (hKw : X tKw = Component.bitsBE (n + 1) kw)
    (hM2 : X tM2 = Component.bitsBE (n + 1) (2 * N)) :
    run (cloop tCl tUD (addModB tKa tKw tM2 tDp)) X =
      Function.update X tKa (Component.bitsBE (n + 1) ((a0 + d * kw) % (2 * N))) := by
  let G : ℕ → Tape.Store 68 := fun i =>
    Function.update X tKa (Component.bitsBE (n + 1) ((a0 + i * kw) % (2 * N)))
  refine (run_cloop tCl tUD _ G X ?_ ?_ ?_).trans (by rw [hUD])
  · funext t'
    fin_cases t' <;> simp [G, Function.update_apply, hKa, Nat.mod_eq_of_lt ha]
  · simp [G, hCl]
  · intro i _ w
    have hlt : (a0 + i * kw) % (2 * N) < 2 * N := Nat.mod_lt _ (by omega)
    rw [run_addModB' (by decide) (by decide) (by decide) _ (n := n) (a := (a0 + i * kw) % (2 * N))
      (b := kw) (m := 2 * N) (by simp [G]) (by simp [G, hKw]) (by simp [G, hM2]) h2N hlt hkw]
    have e : ((a0 + i * kw) % (2 * N) + kw) % (2 * N) = (a0 + (i + 1) * kw) % (2 * N) := by
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mul, Nat.one_mul]
    funext t'
    fin_cases t' <;> simp [G, Function.update_apply, e, hDp]

/-- The sign word of the element with `k`: `0 1^N` if `k` is even, else zeros. -/
def zt (N kw : ℕ) : List Bool :=
  if kw % 2 = 1 then List.replicate (N + 1) false else false :: List.replicate N true

theorem run_jPre (X : Tape.Store 68) {kw : ℕ} (h2N : 2 * N < 2 ^ n) (hkw : kw < 2 * N)
    (hM2 : X tM2 = Component.bitsBE (n + 1) (2 * N)) (hKw : X tKw = Component.bitsBE (n + 1) kw)
    (hDp : X tDp = []) (hONEw : X tONEw = Component.bitsBE (n + 1) 1)
    (hZf : X tZf = false :: List.replicate N true) :
    run jPre X = Function.update (Function.update (Function.update X
      tNK (Component.bitsBE (n + 1) ((2 * N - kw) % (2 * N))))
      tPar (carryOp parOp (Component.bitsBE (n + 1) kw) (Component.bitsBE (n + 1) 1)).2)
      tZT (zt N kw) := by
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  simp only [jPre, run_seqs_cons, run_seqs_nil, sub, run_prim, Prim.apply]
  simp (config := { decide := true }) only [Function.update_self, Function.update_idem,
    Function.update_of_ne, ne_eq, not_false_eq_true, hM2, hKw]
  rw [carryOp_sub_bitsBE (by omega) (by omega)]
  rw [run_condSub' (by decide) (by decide) (by decide) _ (n := n) (a := 2 * N - kw) (m := 2 * N)
    (by simp) (by simp [hM2]) h2N (by omega)]
  rw [run_ifBit]
  simp (config := { decide := true }) only [Function.update_self, Function.update_idem,
    Function.update_of_ne, ne_eq, not_false_eq_true, hKw, hONEw, hZf, hd_carryOp_parOp]
  by_cases h : kw % 2 = 1
  · simp only [h, decide_true, ite_true, run_setZero, zt]
    funext t'
    fin_cases t' <;> simp [Function.update_apply, hDp]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, run_prim, Prim.apply,
      carryOp_keepOp, zt]
    funext t'
    fin_cases t' <;> simp [Function.update_apply, hDp]

theorem run_jPost (X : Tape.Store 68) {kw d : ℕ} (h2N : 2 * N < 2 ^ n) (hkw : kw < 2 * N)
    (hUD : (X tUD).length = d) (hCl : X tCl = []) (hDp : X tDp = [])
    (hKw : X tKw = Component.bitsBE (n + 1) kw) (hM2 : X tM2 = Component.bitsBE (n + 1) (2 * N))
    (hTt : (X tTt).length = n + 1) (hNK : (X tNK).length = n + 1) (hPar : (X tPar).length = n + 1)
    (hZT : (X tZT).length = N + 1) :
    run jPost X = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update X
      tKw (Component.bitsBE (n + 1) ((kw + d * kw) % (2 * N)))) tKa (List.replicate (n + 1) false))
      tTt (List.replicate (n + 1) false)) tNK (List.replicate (n + 1) false))
      tPar (List.replicate (n + 1) false)) tZT (List.replicate (N + 1) false) := by
  simp only [jPost, run_seqs_cons, run_seqs_nil]
  rw [run_copy]
  rw [run_kaLoop _ (n := n) (N := N) (a0 := kw) (kw := kw) (d := d) h2N hkw hkw (by simp [hUD])
    (by simp [hCl]) (by simp [hDp]) (by simp [hKw]) (by simp [hKw]) (by simp [hM2])]
  simp only [run_copy, run_setZero]
  funext t'
  fin_cases t' <;> simp [Function.update_apply, hTt, hNK, hPar, hZT]

theorem run_jBody (Y : Tape.Store 68) {K W kw d R : ℕ} {Pre : List Bool} {es as : ℕ → ℕ}
    (hN : 0 < N)
    (h2N : 2 * N < 2 ^ n) (hes : ∀ i, es i < 2 * N) (has : ∀ i, as i < 2 ^ K)
    (hkw : kw < 2 * N) (hUN : (Y tUN).length = N) (hCt : Y tCt = []) (hR : N * K ≤ R)
    (hUD : (Y tUD).length = d) (hKw : Y tKw = Component.bitsBE (n + 1) kw)
    (hZf : Y tZf = false :: List.replicate N true) (hKa : Y tKa = List.replicate (n + 1) false)
    (hPar : Y tPar = List.replicate (n + 1) false) (hZT : Y tZT = List.replicate (N + 1) false)
    (hNK : Y tNK = List.replicate (n + 1) false)
    (hUW : (Y tUW).length = W) (hCi : Y tCi = []) (hCl : Y tCl = [])
    (hTw : (Y tTw).length = n + 1) (hTa : (Y tTa).length = K + 1)
    (hTE : Y tTE = (List.range W).flatMap fun i => Component.bitsBE (n + 1) (es i))
    (hTA : Y tTA = (List.range W).flatMap fun i => wide K (as i))
    (hEw : Y tEw = List.replicate (n + 1) false) (hAw : Y tAw = List.replicate (K + 1) false)
    (hV : Y tV = List.replicate (n + 1) false) (hD1 : Y tD1 = List.replicate (n + 1) false)
    (hD2 : Y tD2 = List.replicate (n + 1) false) (hNKs : Y tNKs = List.replicate (n + 1) false)
    (hAn : Y tAn = List.replicate (K + 1) false) (hDk : Y tDk = List.replicate (K + 1) false)
    (hDs : Y tDs = []) (hDp : Y tDp = [])
    (hO : Y tO = List.replicate (n + 1) false) (hM2 : Y tM2 = Component.bitsBE (n + 1) (2 * N))
    (hNw : Y tNw = Component.bitsBE (n + 1) N) (hT : Y tTt = Component.bitsBE (n + 1) 0)
    (hTN : Y tTN = List.replicate (n + 1) false) (hZw : Y tZw = Component.bitsBE (n + 1) 0)
    (hP : Y tP = List.replicate (K + 1) false)
    (hTOP : Y tTOP = topM K) (hLOW : Y tLOW = lowM K)
    (hC2 : Y tC2 = []) (hZ : Y tZ = []) (hONEw : Y tONEw = Component.bitsBE (n + 1) 1)
    (hONEK : Y tONEK = oneM K) (hUK : (Y tUK).length = K)
    (hQ : Y tQ = List.replicate R false ++ Pre) (hFx : Y tFx = []) :
    run jBody Y = Function.update (Function.update Y tKw
      (Component.bitsBE (n + 1) ((kw + d * kw) % (2 * N)))) tQ
      (List.replicate (R - N * K) false ++
        (Pre ++ outs N K W ((2 * N - kw) % (2 * N)) (Y tU2N) (zt N kw) es as N)) := by
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  simp only [jBody, run_seqs_cons, run_seqs_nil]
  rw [run_jPre Y h2N hkw hM2 hKw hDp hONEw hZf]
  have hnk : (2 * N - kw) % (2 * N) < 2 * N := Nat.mod_lt _ (by omega)
  rw [run_tLoop _ (n := n) (N := N) (K := K) (W := W) (nk := (2 * N - kw) % (2 * N)) (R := R)
    (Pre := Pre) (es := es) (as := as) hN h2N hes has hnk
    (by simp [hUN]) (by simp [hCt]) hR (by simp [hUW]) (by simp [hCi]) (by simp [hCl])
    (by simp [hTw]) (by simp [hTa]) (by simp [hTE]) (by simp [hTA]) (by simp [hEw])
    (by simp [hAw]) (by simp [hV]) (by simp [hD1]) (by simp [hD2]) (by simp [hNKs])
    (by simp [hAn]) (by simp [hDk]) (by simp [hDs]) (by simp [hDp]) (by simp [hO])
    (by simp [hM2]) (by simp [hNw]) (by simp [hT]) (by simp [hTN]) (by simp [hZw]) (by simp)
    (by simp [hP]) (by simp [hTOP]) (by simp [hLOW]) (by simp [hC2]) (by simp [hZ])
    (by simp [hONEw]) (by simp [hONEK]) (by simp [hUK]) (by simp [hQ]) (by simp [hFx])]
  rw [run_jPost _ (n := n) (N := N) (kw := kw) (d := d) h2N hkw
    (by simp [tGs, hUD]) (by simp [tGs, hCl]) (by simp [tGs, hDp]) (by simp [tGs, hKw])
    (by simp [tGs, hM2]) (by simp [tGs]) (by simp [tGs]) (by simp [tGs])
    (by simp [tGs, zt]; split_ifs <;> simp)]
  funext t'
  fin_cases t' <;> simp [tGs, Function.update_apply, hKa, hT, hPar, hZT, hNK, bitsBE_zero]

/-- The automorphism exponents: `k_0 = 1`, `k_{j+1} = (1 + d) k_j mod 2N`. -/
def kS (N d : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => (kS N d j + d * kS N d j) % (2 * N)

theorem kS_lt {N d : ℕ} (hN : 0 < N) : ∀ j, kS N d j < 2 * N
  | 0 => by simp [kS]; omega
  | j + 1 => Nat.mod_lt _ (by omega)

/-- The coefficients of the elements `j' < j`. -/
def allOuts (N K W d : ℕ) (c2 : List Bool) (es as : ℕ → ℕ) (j : ℕ) : List Bool :=
  (List.range j).flatMap fun j' =>
    outs N K W ((2 * N - kS N d j') % (2 * N)) c2 (zt N (kS N d j')) es as N

/-- The stage store after `j` elements. -/
def mG (n N K W d : ℕ) (es as : ℕ → ℕ) (Y : Tape.Store 68) (j : ℕ) : Tape.Store 68 :=
  Function.update (Function.update Y tKw (Component.bitsBE (n + 1) (kS N d j))) tQ
    (List.replicate ((W - j) * (N * K)) false ++ allOuts N K W d (Y tU2N) es as j)

theorem run_mainLoop (Y : Tape.Store 68) {K W d : ℕ} {es as : ℕ → ℕ}
    (hN : 0 < N)
    (h2N : 2 * N < 2 ^ n) (hes : ∀ i, es i < 2 * N) (has : ∀ i, as i < 2 ^ K)
    (hCj : Y tCj = []) (hUN : (Y tUN).length = N) (hCt : Y tCt = [])
    (hUD : (Y tUD).length = d) (hKw : Y tKw = Component.bitsBE (n + 1) 1)
    (hZf : Y tZf = false :: List.replicate N true) (hKa : Y tKa = List.replicate (n + 1) false)
    (hPar : Y tPar = List.replicate (n + 1) false) (hZT : Y tZT = List.replicate (N + 1) false)
    (hNK : Y tNK = List.replicate (n + 1) false)
    (hUW : (Y tUW).length = W) (hCi : Y tCi = []) (hCl : Y tCl = [])
    (hTw : (Y tTw).length = n + 1) (hTa : (Y tTa).length = K + 1)
    (hTE : Y tTE = (List.range W).flatMap fun i => Component.bitsBE (n + 1) (es i))
    (hTA : Y tTA = (List.range W).flatMap fun i => wide K (as i))
    (hEw : Y tEw = List.replicate (n + 1) false) (hAw : Y tAw = List.replicate (K + 1) false)
    (hV : Y tV = List.replicate (n + 1) false) (hD1 : Y tD1 = List.replicate (n + 1) false)
    (hD2 : Y tD2 = List.replicate (n + 1) false) (hNKs : Y tNKs = List.replicate (n + 1) false)
    (hAn : Y tAn = List.replicate (K + 1) false) (hDk : Y tDk = List.replicate (K + 1) false)
    (hDs : Y tDs = []) (hDp : Y tDp = [])
    (hO : Y tO = List.replicate (n + 1) false) (hM2 : Y tM2 = Component.bitsBE (n + 1) (2 * N))
    (hNw : Y tNw = Component.bitsBE (n + 1) N) (hT : Y tTt = Component.bitsBE (n + 1) 0)
    (hTN : Y tTN = List.replicate (n + 1) false) (hZw : Y tZw = Component.bitsBE (n + 1) 0)
    (hP : Y tP = List.replicate (K + 1) false)
    (hTOP : Y tTOP = topM K) (hLOW : Y tLOW = lowM K)
    (hC2 : Y tC2 = []) (hZ : Y tZ = []) (hONEw : Y tONEw = Component.bitsBE (n + 1) 1)
    (hONEK : Y tONEK = oneM K) (hUK : (Y tUK).length = K)
    (hQ : Y tQ = List.replicate (W * (N * K)) false) (hFx : Y tFx = []) :
    run mainLoop Y = mG n N K W d es as Y W := by
  refine (run_cloop tCj tUW jBody (mG n N K W d es as Y) Y ?_ ?_ ?_).trans (by rw [hUW])
  · funext t'
    fin_cases t' <;> simp [mG, Function.update_apply, hKw, hQ, kS, allOuts]
  · simp [mG, Function.update_apply, hCj]
  · intro j hj w
    rw [hUW] at hj
    have hR : N * K ≤ (W - j) * (N * K) := by
      have : 1 ≤ W - j := by omega
      calc N * K = 1 * (N * K) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ this
    rw [run_jBody _ (n := n) (N := N) (K := K) (W := W) (kw := kS N d j) (d := d)
      (R := (W - j) * (N * K)) (Pre := allOuts N K W d (Y tU2N) es as j) (es := es) (as := as)
      hN h2N hes has (kS_lt hN j)
      (by simp [mG, hUN]) (by simp [mG, hCt]) hR (by simp [mG, hUD]) (by simp [mG])
      (by simp [mG, hZf]) (by simp [mG, hKa]) (by simp [mG, hPar]) (by simp [mG, hZT])
      (by simp [mG, hNK]) (by simp [mG, hUW]) (by simp [mG, hCi]) (by simp [mG, hCl])
      (by simp [mG, hTw]) (by simp [mG, hTa]) (by simp [mG, hTE]) (by simp [mG, hTA])
      (by simp [mG, hEw]) (by simp [mG, hAw]) (by simp [mG, hV]) (by simp [mG, hD1])
      (by simp [mG, hD2]) (by simp [mG, hNKs]) (by simp [mG, hAn]) (by simp [mG, hDk])
      (by simp [mG, hDs]) (by simp [mG, hDp]) (by simp [mG, hO]) (by simp [mG, hM2])
      (by simp [mG, hNw]) (by simp [mG, hT]) (by simp [mG, hTN]) (by simp [mG, hZw])
      (by simp [mG, hP]) (by simp [mG, hTOP]) (by simp [mG, hLOW]) (by simp [mG, hC2])
      (by simp [mG, hZ]) (by simp [mG, hONEw]) (by simp [mG, hONEK]) (by simp [mG, hUK])
      (by simp [mG]) (by simp [mG, hFx])]
    have e1 : (W - j) * (N * K) - N * K = (W - (j + 1)) * (N * K) := by
      rw [← Nat.sub_one_mul]; congr 1
    have e2 : allOuts N K W d (Y tU2N) es as j ++
        outs N K W ((2 * N - kS N d j) % (2 * N)) (Y tU2N) (zt N (kS N d j)) es as N =
        allOuts N K W d (Y tU2N) es as (j + 1) := by
      simp [allOuts, List.range_succ, List.flatMap_append]
    funext t'
    fin_cases t' <;> simp [mG, Function.update_apply, e1, e2, kS]

end

end SigabaNeo.Circuit.RingOps.LutTM
