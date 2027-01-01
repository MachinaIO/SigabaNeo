import SigabaNeoStd.Machines.ComponentMachine.Gaussian.RunAttempt
import SigabaNeoStd.Machines.ComponentMachine.Gaussian.Time
import SigabaNeoStd.Machines.ComponentMachine.Gaussian.Props
import SigabaNeoStd.Machines.ComponentMachine.Gaussian.Extra

/-!
# The coefficient loop of the Gaussian sampler machine

After the templates (`SG`) and the coins `l` on tape `11`, `postMainG` copies the empty output
register to tape `4`, runs `innerG` once per coefficient and shifts the `K` low bits of the
register `12` into the output (`emitG`), then clears every tape from `5` on (`run_postMainG`).
Its time is between `(n N (Y + K))²` and a constant times `(n N (Y + K + 1) + 1) (L + 1)` for a
bound `L` on the word lengths and `Y = tapeBits X` (`time_postMainG`).
-/

namespace SigabaNeo.ComponentMachines.Gaussian

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler SigabaNeo.Lattices.Trapdoor.MP12

/-! ### The program -/

/-- Shift the last `K` bits of the register `12` into the output register `4`. -/
def emitG : Prog 40 := .seq (.prim (.copy 15 12)) (.seq (.prim (.tail 15)) (.seq (.prim (.clear 12))
  (.seq (.prim (.copy 13 7)) (shiftL 13 4 15))))

/-- One coefficient. -/
def coefBodyG : Prog 40 := .seq (.prim (.copy 12 9)) (.seq innerG emitG)

/-- Clear the tapes of a list, then tape `5`. -/
def clearL : List (Fin 40) → Prog 40
  | [] => .prim (.clear 5)
  | i :: l => .seq (.prim (.clear i)) (clearL l)

/-- Clear every tape from `5` on. -/
def cleanupG : Prog 40 := clearL [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
  23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]

def postMainG : Prog 40 := .seq (.prim (.copy 4 16)) (.seq (.loop 5 coefBodyG) cleanupG)

theorem noGrow_postMainG : postMainG.NoGrow := by decide

theorem wf_postMainG : postMainG.WF := wf_of_wfB (by decide)

theorem obl_clearL : ∀ l : List (Fin 40), (clearL l).Obl
  | [] => .prim _
  | _ :: l => .seq (.prim _) (obl_clearL l)

theorem obl_postMainG : postMainG.Obl := by
  refine .seq (.prim _) (.seq (.loop _ (.seq (.prim _) (.seq obl_innerG ?_))) (obl_clearL _))
  unfold emitG shiftL push sin
  exact .seq (.prim _) (.seq (.prim _) (.seq (.prim _) (.seq (.prim _)
    (.loop _ (.seq (.ifBit _ (.prim _) (.prim _) rfl) (.prim _))))))

theorem cnt_clearL (M : ℕ) : ∀ (l : List (Fin 40)) (s : Store 40),
    cnt M (clearL l) s = (l.length + 1) * (2 * M + 3)
  | [], s => by simp [clearL, cnt, Prim.pad]
  | i :: l, s => by
    show cnt M (.prim (.clear i)) s + cnt M (clearL l) _ = _
    rw [cnt_clearL M l]
    simp only [cnt, Prim.pad, List.length_cons]; ring

/-! ### Stores -/

variable (n N K X : ℕ) (l : List Bool)

/-- The round stores (the counter `5` excepted). -/
def GsG (j : ℕ) : Store 40 :=
  Function.update (Function.update (Function.update (SG n N K X) 4
    ((rp false (n * N * K)).drop (j * K) ++ outs K (Dyadic.tapeBits X) l (gaussN K X) j)) 5 [])
      11 (l.drop (j * Dyadic.tapeBits X))

variable {n N K X l}

theorem attemptStore_round (hK : 1 ≤ K) (j : ℕ) (w : List Bool) :
    AttemptStore K X (Function.update (Function.update (GsG n N K X l j) 5 w) 12
      (rp false (K + 1))) := by
  constructor <;> simp [GsG, SG, length_QM1w, bitsVal_QM1w hK]

theorem tm_round (j : ℕ) (w v : List Bool) :
    Tm X (Function.update (Function.update (GsG n N K X l j) 5 w) 12 v) := by
  constructor <;> simp [GsG, SG]

theorem coef_stepG (hK : 1 ≤ K) (hl : l.length = n * N * (Dyadic.tapeBits X)) {j : ℕ}
    (hj : j < n * N) (w : List Bool) :
    run coefBodyG (Function.update (GsG n N K X l j) 5 w) =
      Function.update (GsG n N K X l (j + 1)) 5 w := by
  set t0 := Function.update (Function.update (GsG n N K X l j) 5 w) 12 (rp false (K + 1))
    with ht0
  have hX : (Dyadic.tapeBits X) ≤ (l.drop (j * (Dyadic.tapeBits X))).length := by
    simp only [List.length_drop, hl]
    have := Nat.mul_le_mul_right (Dyadic.tapeBits X) (show j + 1 ≤ n * N by omega)
    rw [Nat.add_mul] at this; omega
  have h1 : run (.prim (.copy 12 9)) (Function.update (GsG n N K X l j) 5 w) = t0 := by
    simp [ht0, GsG, SG]
  have e11 : t0 11 = l.drop (j * (Dyadic.tapeBits X)) := by simp [ht0, GsG]
  have h2 := run_innerG hK t0 (attemptStore_round hK j w) (by simp [ht0, GsG, SG])
    (by simp [ht0]) (by simp [ht0, GsG, SG]) (by simp [ht0, GsG, SG]) (by rw [e11]; exact hX)
  rw [e11, ← gaussN_take] at h2
  set v := gaussN K X ((l.drop (j * (Dyadic.tapeBits X))).take (Dyadic.tapeBits X)) with hv
  set t1 := Function.update (Function.update t0 11 ((l.drop (j * (Dyadic.tapeBits X))).drop (Dyadic.tapeBits X))) 12
    (Circuit.Component.bitsBE (K + 1) v) with ht1
  have e2 : run (.seq (.prim (.copy 15 12)) (.seq (.prim (.tail 15)) (.seq (.prim (.clear 12))
      (.prim (.copy 13 7))))) t1 =
      Function.update (Function.update (Function.update t1 15 (Circuit.Component.bitsBE K v)) 12 [])
        13 (rp true K) := by
    simp only [run_seq, run_copy, run_tail, run_clear]
    funext i
    fin_cases i <;> simp [Function.update_apply, ht1, ht0, GsG, SG, bitsBE_succ]
  set t2 := Function.update (Function.update t1 15 (Circuit.Component.bitsBE K v)) 12 [] with ht2
  have e3 : run coefBodyG (Function.update (GsG n N K X l j) 5 w) =
      run (shiftL 13 4 15) (Function.update t2 13 (rp true K)) := by
    rw [← e2]; simp only [coefBodyG, emitG, run_seq, h1, h2]
  rw [e3, run_shiftL (by decide) (by decide) (by decide) _ _ (by simp [ht2])]
  have e4 : t2 4 = (rp false (n * N * K)).drop (j * K) ++ outs K (Dyadic.tapeBits X) l (gaussN K X) j := by
    simp [ht2, ht1, ht0, GsG]
  have e5 : t2 15 = Circuit.Component.bitsBE K v := by simp [ht2]
  rw [e4, e5, Circuit.Component.length_bitsBE,
    out_step n N K (Dyadic.tapeBits X) l (gaussN K X) hj _ (Circuit.Component.length_bitsBE _ _), ← outs_succ]
  funext i
  fin_cases i <;>
    simp [Function.update_apply, ht2, ht1, ht0, GsG, SG, List.drop_drop, Nat.add_mul, Nat.add_comm]

theorem copy_startG :
    run (.prim (.copy 4 16)) (Function.update (SG n N K X) 11 l) =
      Function.update (GsG n N K X l 0) 5 (rp true (n * N)) := by
  funext i; fin_cases i <;> simp [Function.update_apply, SG, GsG, outs]

theorem run_clearL : ∀ (L : List (Fin 40)) (s : Store 40),
    run (clearL L) s = fun i => if i ∈ L ∨ i = 5 then [] else s i
  | [], s => by
    funext i; by_cases h : i = 5 <;> simp [clearL, h]
  | a :: L, s => by
    show run (clearL L) (run (.prim (.clear a)) s) = _
    rw [run_clearL L]
    funext i
    by_cases h : i = a
    · subst h; simp
    · simp [h]

theorem run_cleanupG :
    run cleanupG (Function.update (GsG n N K X l (n * N)) 5 []) =
      ofList [Wb n, Wb N, Wb K, Wb X, outs K (Dyadic.tapeBits X) l (gaussN K X) (n * N)] := by
  rw [cleanupG, run_clearL]
  funext i; fin_cases i <;> simp [Function.update_apply, GsG, SG]

/-- **The coefficient loop**: the output register holds the `K`-bit coefficients of the `n N`
blocks of coins; every tape from `5` on is blank. -/
theorem run_postMainG (hK : 1 ≤ K) (hl : l.length = n * N * Dyadic.tapeBits X) :
    run postMainG (Function.update (SG n N K X) 11 l) =
      ofList [Wb n, Wb N, Wb K, Wb X, outs K (Dyadic.tapeBits X) l (gaussN K X) (n * N)] := by
  rw [postMainG, run_seq, copy_startG, run_seq,
    run_stage 5 _ (GsG n N K X l) (rp true (n * N)) fun j hj w =>
      coef_stepG hK hl (by simpa using hj) w, List.length_replicate, run_cleanupG]

end SigabaNeo.ComponentMachines.Gaussian
