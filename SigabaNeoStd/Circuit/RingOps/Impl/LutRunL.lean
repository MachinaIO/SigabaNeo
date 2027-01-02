import SigabaNeoStd.Circuit.RingOps.Impl.LutRunI
import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.RingLoops

/-!
# The loop over the entries of the innermost loop of `LutCoefs`

`run_iLoop`: the loop `cloop tCi tUW iBody` through the stage stores `iG`, with the offsets `oS`
and the accumulators `pS` defined by recursion on the entry.
-/

namespace SigabaNeo.Circuit.RingOps.LutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic

section

variable {n N : ℕ}

/-- The offsets: `o_{i+1} = o_i + nk mod 2N` while `i < |c2|`. -/
def oS (N nk o0 : ℕ) (c2 : List Bool) : ℕ → ℕ
  | 0 => o0
  | i + 1 => (oS N nk o0 c2 i + if c2.drop i = [] then 0 else nk) % (2 * N)

/-- The accumulators. -/
def pS (N K t nk o0 p0 : ℕ) (c2 z : List Bool) (es as : ℕ → ℕ) : ℕ → ℕ
  | 0 => p0
  | i + 1 => pI K (as i) (pS N K t nk o0 p0 c2 z es as i)
      (vI N (es i) (oS N nk o0 c2 i) (hd (z.drop i))) t N

theorem oS_lt {N nk o0 : ℕ} {c2 : List Bool} (hN : 0 < N) (ho : o0 < 2 * N) :
    ∀ i, oS N nk o0 c2 i < 2 * N
  | 0 => ho
  | i + 1 => Nat.mod_lt _ (by omega)

theorem pS_lt {N K t nk o0 p0 : ℕ} {c2 z : List Bool} {es as : ℕ → ℕ} (hp : p0 < 2 ^ K)
    (ha : ∀ i, as i < 2 ^ K) : ∀ i, pS N K t nk o0 p0 c2 z es as i < 2 ^ K
  | 0 => hp
  | i + 1 => pI_lt (ha i) (pS_lt hp ha i)

/-- The stage store after `i` entries. -/
def iG (n N K t nk o0 p0 : ℕ) (es as : ℕ → ℕ) (B : Tape.Store 68) (i : ℕ) : Tape.Store 68 :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update B
      tTE (rot (i * (n + 1)) (B tTE))) tTA (rot (i * (K + 1)) (B tTA)))
      tO (Component.bitsBE (n + 1) (oS N nk o0 (B tC2) i)))
      tC2 ((B tC2).drop i)) tZ ((B tZ).drop i))
      tP (wide K (pS N K t nk o0 p0 (B tC2) (B tZ) es as i))

theorem run_iLoop (B : Tape.Store 68) {K W t nk o0 p0 : ℕ} {es as : ℕ → ℕ} (hN : 0 < N)
    (h2N : 2 * N < 2 ^ n) (hes : ∀ i, es i < 2 * N) (has : ∀ i, as i < 2 ^ K)
    (ho0 : o0 < 2 * N) (hp0 : p0 < 2 ^ K) (ht : t < N) (hnk : nk < 2 * N)
    (hUW : (B tUW).length = W) (hCi : B tCi = []) (hCl : B tCl = [])
    (hTw : (B tTw).length = n + 1) (hTa : (B tTa).length = K + 1)
    (hTE : B tTE = (List.range W).flatMap fun i => Component.bitsBE (n + 1) (es i))
    (hTA : B tTA = (List.range W).flatMap fun i => wide K (as i))
    (hEw : B tEw = List.replicate (n + 1) false) (hAw : B tAw = List.replicate (K + 1) false)
    (hV : B tV = List.replicate (n + 1) false) (hD1 : B tD1 = List.replicate (n + 1) false)
    (hD2 : B tD2 = List.replicate (n + 1) false) (hNKs : B tNKs = List.replicate (n + 1) false)
    (hAn : B tAn = List.replicate (K + 1) false) (hDk : B tDk = List.replicate (K + 1) false)
    (hDs : B tDs = []) (hDp : B tDp = [])
    (hO : B tO = Component.bitsBE (n + 1) o0) (hM2 : B tM2 = Component.bitsBE (n + 1) (2 * N))
    (hNw : B tNw = Component.bitsBE (n + 1) N) (hT : B tTt = Component.bitsBE (n + 1) t)
    (hTN : B tTN = Component.bitsBE (n + 1) (t + N)) (hZw : B tZw = Component.bitsBE (n + 1) 0)
    (hNK : B tNK = Component.bitsBE (n + 1) nk) (hP : B tP = wide K p0)
    (hTOP : B tTOP = topM K) (hLOW : B tLOW = lowM K) :
    run (cloop tCi tUW iBody) B = iG n N K t nk o0 p0 es as B W := by
  have lTE : (B tTE).length = W * (n + 1) := by
    rw [hTE]; exact flatMap_range_len fun c _ => by simp
  have lTA : (B tTA).length = W * (K + 1) := by
    rw [hTA]; exact flatMap_range_len fun c _ => by simp
  rw [← hUW]
  refine run_cloop tCi tUW iBody (iG n N K t nk o0 p0 es as B) B ?_ ?_ ?_
  · funext t'
    fin_cases t' <;> simp [iG, Function.update_apply, hO, hP, rot_zero, oS, pS]
  · simp [iG, Function.update_apply, hCi]
  · intro i hi w
    rw [hUW] at hi
    have hiw : (i + 1) * (n + 1) ≤ W * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    have hia : (i + 1) * (K + 1) ≤ W * (K + 1) := Nat.mul_le_mul_right _ (by omega)
    have eTE : ((rot (i * (n + 1)) (B tTE))).take (n + 1) = Component.bitsBE (n + 1) (es i) := by
      rw [take_rot (by rw [lTE]; simpa [Nat.succ_mul] using hiw)]
      have := blkW_flatMap (L := n + 1) (f := fun i => Component.bitsBE (n + 1) (es i))
        (fun j _ => by simp) hi
      rw [blkW] at this; rw [hTE]; exact this
    have eTA : ((rot (i * (K + 1)) (B tTA))).take (K + 1) = wide K (as i) := by
      rw [take_rot (by rw [lTA]; simpa [Nat.succ_mul] using hia)]
      have := blkW_flatMap (L := K + 1) (f := fun i => wide K (as i))
        (fun j _ => by simp) hi
      rw [blkW] at this; rw [hTA]; exact this
    have hlTE : n + 1 ≤ (rot (i * (n + 1)) (B tTE)).length := by
      rw [length_rot _ _ (by rw [lTE]; exact Nat.mul_le_mul_right _ (by omega)), lTE]
      exact le_trans (by simp) hiw
    have hlTA : K + 1 ≤ (rot (i * (K + 1)) (B tTA)).length := by
      rw [length_rot _ _ (by rw [lTA]; exact Nat.mul_le_mul_right _ (by omega)), lTA]
      exact le_trans (by simp) hia
    rw [run_iBody _ (n := n) (N := N) (K := K) (e := es i) (a := as i)
      (o := oS N nk o0 (B tC2) i) (p := pS N K t nk o0 p0 (B tC2) (B tZ) es as i) (t := t)
      (nk := nk) hN h2N (hes i) (has i) (oS_lt hN ho0 i) (pS_lt hp0 has i) ht hnk
      (by simp [iG, hCl]) (by simp [iG, hTw]) (by simp [iG, hTa]) (by simpa [iG] using hlTE)
      (by simpa [iG] using eTE) (by simpa [iG] using hlTA) (by simpa [iG] using eTA)
      (by simp [iG, hEw]) (by simp [iG, hAw]) (by simp [iG, hV]) (by simp [iG, hD1])
      (by simp [iG, hD2]) (by simp [iG, hNKs]) (by simp [iG, hAn]) (by simp [iG, hDk])
      (by simp [iG, hDs]) (by simp [iG, hDp]) (by simp [iG]) (by simp [iG, hM2])
      (by simp [iG, hNw]) (by simp [iG, hT]) (by simp [iG, hTN]) (by simp [iG, hZw])
      (by simp [iG, hNK]) (by simp [iG]) (by simp [iG, hTOP]) (by simp [iG, hLOW])]
    have r1 : rot (n + 1) (rot (i * (n + 1)) (B tTE)) = rot ((i + 1) * (n + 1)) (B tTE) := by
      rw [rot_rot (by rw [lTE]; simpa [Nat.succ_mul] using hiw), Nat.succ_mul]
    have r2 : rot (K + 1) (rot (i * (K + 1)) (B tTA)) = rot ((i + 1) * (K + 1)) (B tTA) := by
      rw [rot_rot (by rw [lTA]; simpa [Nat.succ_mul] using hia), Nat.succ_mul]
    funext t'
    fin_cases t' <;> simp [iG, Function.update_apply, oS, pS, r1, r2, List.tail_drop]

end

end SigabaNeo.Circuit.RingOps.LutTM
