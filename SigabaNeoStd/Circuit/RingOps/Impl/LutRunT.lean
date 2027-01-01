import SigabaNeoStd.Circuit.RingOps.Impl.LutRunL

/-!
# One coefficient of the `LutCoefs` program

`run_tBody`: the loop over the entries, the canonical value appended to the output queue, and
`t := t + 1`.
-/

namespace SigabaNeo.Circuit.RingOps.LutTM

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic

section

variable {n N : ℕ}

/-- The canonical coefficient `t` computed by the loop over the entries. -/
def cT (N K W t nk : ℕ) (c2 z : List Bool) (es as : ℕ → ℕ) : ℕ :=
  canonV K (pS N K t nk 0 0 c2 z es as W)

theorem push_wide {K c : ℕ} (hc : c < 2 ^ K) :
    (wide K c ++ [hd (wide K c)]).tail = Component.bitsBE K c ++ [false] := by
  have h : c.testBit K = false := Nat.testBit_eq_false_of_lt hc
  rw [wide, bitsBE_succ, h]
  rfl

theorem run_tBody (Y : Tape.Store 68) {K W t nk : ℕ} {es as : ℕ → ℕ} (hN : 0 < N)
    (h2N : 2 * N < 2 ^ n) (hes : ∀ i, es i < 2 * N) (has : ∀ i, as i < 2 ^ K)
    (ht : t < N) (hnk : nk < 2 * N)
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
    (hNw : Y tNw = Component.bitsBE (n + 1) N) (hT : Y tTt = Component.bitsBE (n + 1) t)
    (hTN : Y tTN = List.replicate (n + 1) false) (hZw : Y tZw = Component.bitsBE (n + 1) 0)
    (hNK : Y tNK = Component.bitsBE (n + 1) nk) (hP : Y tP = List.replicate (K + 1) false)
    (hTOP : Y tTOP = topM K) (hLOW : Y tLOW = lowM K)
    (hC2 : Y tC2 = []) (hZ : Y tZ = []) (hONEw : Y tONEw = Component.bitsBE (n + 1) 1)
    (hONEK : Y tONEK = oneM K) (hUK : (Y tUK).length = K) (hQl : K ≤ (Y tQ).length)
    (hQ : (Y tQ).take K = List.replicate K false) (hFx : Y tFx = []) :
    run tBody Y = Function.update (Function.update Y tTt (Component.bitsBE (n + 1) (t + 1))) tQ
      ((Y tQ).drop K ++ Component.bitsBE K (cT N K W t nk (Y tU2N) (Y tZT) es as)) := by
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have lTE : (Y tTE).length = W * (n + 1) := by
    rw [hTE]; exact flatMap_range_len fun c _ => by simp
  have lTA : (Y tTA).length = W * (K + 1) := by
    rw [hTA]; exact flatMap_range_len fun c _ => by simp
  simp only [tBody, run_seqs_cons, run_seqs_nil]
  have e1 : run (add tTN tNw) (run (.prim (.copy tTN tTt)) Y) =
      Function.update Y tTN (Component.bitsBE (n + 1) (t + N)) := by
    simp only [add, run_prim, Prim.apply, Function.update_self, hT, hNw,
      Function.update_idem]
    simp (config := { decide := true }) only [Function.update_of_ne, ne_eq, hNw,
      not_false_eq_true]
    rw [carryOp_add_bitsBE (by omega)]
  rw [e1]
  generalize hB : run (.prim (.copy tZ tZT)) (run (.prim (.copy tC2 tU2N))
    (Function.update Y tTN (Component.bitsBE (n + 1) (t + N)))) = B
  have hB' : B = Function.update (Function.update (Function.update Y tTN
      (Component.bitsBE (n + 1) (t + N))) tC2 (Y tU2N)) tZ (Y tZT) := by
    rw [← hB]; simp
  subst hB'
  rw [run_iLoop _ (n := n) (N := N) (K := K) (W := W) (t := t) (nk := nk) (o0 := 0) (p0 := 0)
    (es := es) (as := as) hN h2N hes has (by omega) (by positivity) ht hnk
    (by simp [hUW]) (by simp [hCi]) (by simp [hCl]) (by simp [hTw]) (by simp [hTa])
    (by simp [hTE]) (by simp [hTA]) (by simp [hEw]) (by simp [hAw]) (by simp [hV])
    (by simp [hD1]) (by simp [hD2]) (by simp [hNKs]) (by simp [hAn]) (by simp [hDk])
    (by simp [hDs]) (by simp [hDp]) (by simp [hO, bitsBE_zero]) (by simp [hM2])
    (by simp [hNw]) (by simp [hT]) (by simp) (by simp [hZw]) (by simp [hNK])
    (by simp [hP, wide_zero]) (by simp [hTOP]) (by simp [hLOW])]
  have hpW := pS_lt (N := N) (K := K) (t := t) (nk := nk) (o0 := 0) (c2 := Y tU2N)
    (z := Y tZT) (es := es) (as := as) (by positivity) has W
  have hc : canonV K (pS N K t nk 0 0 (Y tU2N) (Y tZT) es as W) < 2 ^ K := by unfold canonV; split_ifs <;> omega
  rw [run_canonB (A := tP) (D := tDk) (ONE := tONEK) (by decide) (by decide) (by decide) hpW _
    (by simp [iG]) (by simp [iG, hONEK])]
  rw [run_push]
  simp only [Function.update_self, push_wide hc]
  rw [run_swapG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (by simp [iG, hCl]) (by simp [iG, hFx]) (by simp [iG, hUK]) (by simp [iG, hUK, hQl])]
  have e2 : ∀ X : Tape.Store 68, X tTt = Component.bitsBE (n + 1) t → X tONEw = Component.bitsBE (n + 1) 1 →
      run (add tTt tONEw) X = Function.update X tTt (Component.bitsBE (n + 1) (t + 1)) := by
    intro X h1 h2
    simp only [add, run_prim, Prim.apply, h1, h2]
    rw [carryOp_add_bitsBE (by omega)]
  rw [e2 _ (by simp [iG, hT]) (by simp [iG, hONEw])]
  have r1 : rot (W * (n + 1)) (Y tTE) = Y tTE := by rw [← lTE, rot_length]
  have r2 : rot (W * (K + 1)) (Y tTA) = Y tTA := by rw [← lTA, rot_length]
  have q1 : List.take K ((Y tQ).drop 0) = List.replicate K false := by simpa using hQ
  funext t'
  fin_cases t' <;> simp [iG, Function.update_apply, r1, r2, hUK, hTN, hDk, hO, hP, hC2, hZ, hQ,
    List.drop_append_of_le_length, cT, List.replicate_succ]

/-- The coefficients `t' < t` of one element, `K` bits each. -/
def outs (N K W nk : ℕ) (c2 z : List Bool) (es as : ℕ → ℕ) (t : ℕ) : List Bool :=
  (List.range t).flatMap fun t' => Component.bitsBE K (cT N K W t' nk c2 z es as)

/-- The stage store after `t` coefficients. -/
def tGs (n N K W nk R : ℕ) (Pre : List Bool) (es as : ℕ → ℕ) (Y : Tape.Store 68) (t : ℕ) :
    Tape.Store 68 :=
  Function.update (Function.update Y tTt (Component.bitsBE (n + 1) t)) tQ
    (List.replicate (R - t * K) false ++ (Pre ++ outs N K W nk (Y tU2N) (Y tZT) es as t))

theorem run_tLoop (Y : Tape.Store 68) {K W nk R : ℕ} {Pre : List Bool} {es as : ℕ → ℕ}
    (hN : 0 < N)
    (h2N : 2 * N < 2 ^ n) (hes : ∀ i, es i < 2 * N) (has : ∀ i, as i < 2 ^ K)
    (hnk : nk < 2 * N) (hUN : (Y tUN).length = N) (hCt : Y tCt = []) (hR : N * K ≤ R)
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
    (hNK : Y tNK = Component.bitsBE (n + 1) nk) (hP : Y tP = List.replicate (K + 1) false)
    (hTOP : Y tTOP = topM K) (hLOW : Y tLOW = lowM K)
    (hC2 : Y tC2 = []) (hZ : Y tZ = []) (hONEw : Y tONEw = Component.bitsBE (n + 1) 1)
    (hONEK : Y tONEK = oneM K) (hUK : (Y tUK).length = K)
    (hQ : Y tQ = List.replicate R false ++ Pre) (hFx : Y tFx = []) :
    run (cloop tCt tUN tBody) Y = tGs n N K W nk R Pre es as Y N := by
  refine (run_cloop tCt tUN tBody (tGs n N K W nk R Pre es as Y) Y ?_ ?_ ?_).trans (by rw [hUN])
  · funext t'
    fin_cases t' <;> simp [tGs, Function.update_apply, hT, hQ, outs]
  · simp [tGs, Function.update_apply, hCt]
  · intro t ht w
    rw [hUN] at ht
    have hle : (t + 1) * K ≤ R := le_trans (Nat.mul_le_mul_right _ (by omega)) hR
    have hle' : K ≤ R - t * K := by rw [Nat.succ_mul] at hle; omega
    rw [run_tBody _ (n := n) (N := N) (K := K) (W := W) (t := t) (nk := nk) (es := es) (as := as)
      hN h2N hes has ht hnk
      (by simp [tGs, hUW]) (by simp [tGs, hCi]) (by simp [tGs, hCl]) (by simp [tGs, hTw])
      (by simp [tGs, hTa]) (by simp [tGs, hTE]) (by simp [tGs, hTA]) (by simp [tGs, hEw])
      (by simp [tGs, hAw]) (by simp [tGs, hV]) (by simp [tGs, hD1]) (by simp [tGs, hD2])
      (by simp [tGs, hNKs]) (by simp [tGs, hAn]) (by simp [tGs, hDk]) (by simp [tGs, hDs])
      (by simp [tGs, hDp]) (by simp [tGs, hO]) (by simp [tGs, hM2]) (by simp [tGs, hNw])
      (by simp [tGs]) (by simp [tGs, hTN]) (by simp [tGs, hZw]) (by simp [tGs, hNK])
      (by simp [tGs, hP]) (by simp [tGs, hTOP]) (by simp [tGs, hLOW]) (by simp [tGs, hC2])
      (by simp [tGs, hZ]) (by simp [tGs, hONEw]) (by simp [tGs, hONEK]) (by simp [tGs, hUK])
      (by simp [tGs]; omega) (by simp [tGs, List.take_append_of_le_length, hle'])
      (by simp [tGs, hFx])]
    have eq : (List.replicate (R - t * K) false ++ (Pre ++ outs N K W nk (Y tU2N) (Y tZT) es as t)).drop K
        ++ Component.bitsBE K (cT N K W t nk (Y tU2N) (Y tZT) es as) =
        List.replicate (R - (t + 1) * K) false ++ (Pre ++ outs N K W nk (Y tU2N) (Y tZT) es as (t + 1)) := by
      rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate, outs, outs,
        List.range_succ, List.flatMap_append, Nat.succ_mul]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      congr 2; omega
    funext t'
    fin_cases t' <;> simp [tGs, Function.update_apply, eq]

end

end SigabaNeo.Circuit.RingOps.LutTM
