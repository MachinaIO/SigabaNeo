import SigabaNeoStd.Machines.ComponentMachine.Sampler.Pre

/-!
# The coefficient loop of the sampler machines

After `preBase` and the coins (`l`, `n N X` bits, on tape `11`), `postMain inner` writes the
output register: tape `4` starts as `0^(n N K)` (a copy of tape `16`); each of the `n N` rounds
of the loop over tape `5` resets the register `12` to `0^(K+1)`, runs `inner`, which consumes the
next `X` coins and leaves the coefficient `f c` of these coins in `K + 1` bits on tape `12`
(`InnerSpec`), and shifts its last `K` bits into the output register (`emit`). At the end every
tape but the parameters and the output is cleared (`run_postMain`).

Every primitive keeps the word lengths (`NoGrow`), so all sweeps cost at most the longest word at
the start; the tapes `10` and `16` (`n N X` and `n N K` bits) are kept during the loop, so each
sweep costs at least their length (`time_postMain`).
-/

namespace SigabaNeo.ComponentMachines.Sampler

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

/-! ### The program -/

/-- Shift the last `K` bits of the register `12` into the output register `4`. -/
def emit : Prog 20 := .seq (.prim (.copy 15 12)) (.seq (.prim (.tail 15)) (.seq (.prim (.clear 12))
  (.seq (.prim (.copy 13 7)) (shiftL 13 4 15))))

/-- One coefficient. -/
def coefBody (inner : Prog 20) : Prog 20 := .seq (.prim (.copy 12 9)) (.seq inner emit)

/-- Clear every tape from `5` on. -/
def cleanup : Prog 20 :=
  .seq (.prim (.clear 5)) <| .seq (.prim (.clear 6)) <| .seq (.prim (.clear 7)) <|
  .seq (.prim (.clear 8)) <| .seq (.prim (.clear 9)) <| .seq (.prim (.clear 10)) <|
  .seq (.prim (.clear 11)) <| .seq (.prim (.clear 12)) <| .seq (.prim (.clear 13)) <|
  .seq (.prim (.clear 14)) <| .seq (.prim (.clear 15)) <| .seq (.prim (.clear 16)) <|
  .seq (.prim (.clear 17)) <| .seq (.prim (.clear 18)) <| .prim (.clear 19)

def postMain (inner : Prog 20) : Prog 20 :=
  .seq (.prim (.copy 4 16)) (.seq (.loop 5 (coefBody inner)) cleanup)

/-- What the coefficient loop needs from `inner`: from a round store (the templates in place, the
register `12` zero, the scratch tapes `13`, `14`, `15` blank, the word `Hw` on tape `17`), it
consumes `X` coins of tape `11` and leaves `f` of them in `K + 1` bits on tape `12`; its steps,
with every sweep charged `M`, are `Rin M`, between `2 M X` and `40 (X + 1) (M + 1)`. -/
structure InnerSpec (inner : Prog 20) (X Y K : ℕ) (Hw : List Bool) (f : List Bool → ℕ)
    (Rin : ℕ → ℕ) : Prop where
  hrun : ∀ t : Store 20, t 6 = rp true X → t 8 = false :: rp true K → t 9 = rp false (K + 1) →
    t 12 = rp false (K + 1) → t 13 = [] → t 14 = [] → t 15 = [] → t 17 = Hw →
    Y ≤ (t 11).length →
    run inner t = Function.update (Function.update t 11 ((t 11).drop Y)) 12
      (Circuit.Component.bitsBE (K + 1) (f ((t 11).take Y)))
  hcnt : ∀ (M : ℕ) (t : Store 20), t 6 = rp true X → cnt M inner t = Rin M
  lo : ∀ M, Y * (2 * M) ≤ Rin M
  hi : ∀ M, Rin M ≤ 40 * (Y + 1) * (M + 1)
  noGrow : inner.NoGrow
  obl : inner.Obl
  wf : inner.WF
  pres5 : inner.Preserves 5
  pres10 : inner.Preserves 10
  pres16 : inner.Preserves 16

section Post

variable {inner : Prog 20} {X Y K : ℕ} {Hw : List Bool} {f : List Bool → ℕ} {Rin : ℕ → ℕ}

theorem noGrow_postMain (h : InnerSpec inner X Y K Hw f Rin) : (postMain inner).NoGrow := by
  have := h.noGrow
  simp only [Prog.NoGrow] at this
  simp [Prog.NoGrow, Prog.noGrowB, postMain, coefBody, emit, cleanup, shiftL, push, sin, this,
    Prim.noGrowB]

theorem obl_postMain (h : InnerSpec inner X Y K Hw f Rin) : (postMain inner).Obl := by
  have := h.obl
  unfold postMain coefBody emit cleanup shiftL push sin
  repeat' first
    | exact this
    | exact Obl.prim _
    | apply Obl.seq
    | apply Obl.loop
    | (refine Obl.ifBit _ ?_ ?_ rfl)

theorem wf_postMain (h : InnerSpec inner X Y K Hw f Rin) : (postMain inner).WF := by
  have hw := h.wf
  have hp := h.pres5
  simp [postMain, coefBody, emit, cleanup, shiftL, push, sin, Prog.WF, Prog.Preserves,
    Prim.writes, hw, hp]

theorem coinFree_postMain (h : InnerSpec inner X Y K Hw f Rin) : (postMain inner).CoinFree :=
  coinFree_of_noGrow (noGrow_postMain h)

end Post

/-! ### Stores -/

variable (n N K X Y : ℕ) (Hw l : List Bool) (f : List Bool → ℕ)

/-- The store after `preBase` with the word `Hw` on tape `17`. -/
def SpH : Store 20 := Function.update (Function.update (Sp n N K X) 10 (rp true (n * N * Y))) 17 Hw

/-- The bits written for the first `j` coefficients. -/
def outs (j : ℕ) : List Bool :=
  (List.range j).flatMap fun i => Circuit.Component.bitsBE K (f ((l.drop (i * Y)).take Y))

/-- The round stores (the counter `5` excepted). -/
def Gs (j : ℕ) : Store 20 := ofList [Wb n, Wb N, Wb K, Wb X,
  (rp false (n * N * K)).drop (j * K) ++ outs K Y l f j, [], rp true X, rp true K,
  false :: rp true K, rp false (K + 1), rp true (n * N * Y), l.drop (j * Y), [], [], [], [],
  rp false (n * N * K), Hw]

theorem outs_succ (j : ℕ) : outs K Y l f (j + 1) =
    outs K Y l f j ++ Circuit.Component.bitsBE K (f ((l.drop (j * Y)).take Y)) := by
  simp [outs, List.range_succ, List.flatMap_append]

theorem out_step {j : ℕ} (hj : j < n * N) (b : List Bool) (hb : b.length = K) :
    ((rp false (n * N * K)).drop (j * K) ++ outs K Y l f j ++ b).drop K =
      (rp false (n * N * K)).drop ((j + 1) * K) ++ (outs K Y l f j ++ b) := by
  have h : K ≤ ((rp false (n * N * K)).drop (j * K)).length := by
    simp only [List.length_drop, List.length_replicate]
    have := Nat.mul_le_mul_right K (show j + 1 ≤ n * N by omega)
    rw [Nat.add_mul] at this; omega
  rw [List.append_assoc, List.drop_append_of_le_length h, List.drop_drop]
  congr 2; ring

variable {n N K X Y Hw l f}

theorem coef_step {inner : Prog 20} {Rin : ℕ → ℕ} (hs : InnerSpec inner X Y K Hw f Rin)
    (hl : l.length = n * N * Y) {j : ℕ} (hj : j < n * N) (w : List Bool) :
    run (coefBody inner) (Function.update (Gs n N K X Y Hw l f j) 5 w) =
      Function.update (Gs n N K X Y Hw l f (j + 1)) 5 w := by
  set t0 := Function.update (Gs n N K X Y Hw l f j) 5 w
  have hX : Y ≤ (l.drop (j * Y)).length := by
    simp only [List.length_drop, hl]
    have := Nat.mul_le_mul_right Y (show j + 1 ≤ n * N by omega)
    rw [Nat.add_mul] at this; omega
  have h1 : run (.prim (.copy 12 9)) t0 = Function.update t0 12 (rp false (K + 1)) := by
    simp [t0, Gs]
  have h2 := hs.hrun (Function.update t0 12 (rp false (K + 1))) (by simp [t0, Gs])
    (by simp [t0, Gs]) (by simp [t0, Gs]) (by simp) (by simp [t0, Gs]) (by simp [t0, Gs])
    (by simp [t0, Gs]) (by simp [t0, Gs]) (by simpa [t0, Gs] using hX)
  have e11 : (Function.update t0 12 (rp false (K + 1))) 11 = l.drop (j * Y) := by simp [t0, Gs]
  rw [e11] at h2
  set v := f ((l.drop (j * Y)).take Y)
  set t1 := Function.update (Function.update (Function.update t0 12 (rp false (K + 1))) 11
    ((l.drop (j * Y)).drop Y)) 12 (Circuit.Component.bitsBE (K + 1) v)
  have e2 : run (.seq (.prim (.copy 15 12)) (.seq (.prim (.tail 15)) (.seq (.prim (.clear 12))
      (.prim (.copy 13 7))))) t1 =
      Function.update (Function.update (Function.update t1 15 (Circuit.Component.bitsBE K v)) 12 [])
        13 (rp true K) := by
    simp only [run_seq, run_copy, run_tail, run_clear]
    funext i
    simp only [Function.update_apply]
    split_ifs <;> simp_all [t1, t0, Gs, bitsBE_succ]
  set t2 := Function.update (Function.update t1 15 (Circuit.Component.bitsBE K v)) 12 []
  have e3 : run (coefBody inner) t0 = run (shiftL 13 4 15) (Function.update t2 13 (rp true K)) := by
    rw [← e2]; simp only [coefBody, emit, run_seq, h1, h2]
  rw [e3, run_shiftL (by decide) (by decide) (by decide) _ _ (by simp [t2])]
  have e4 : t2 4 = (rp false (n * N * K)).drop (j * K) ++ outs K Y l f j := by simp [t2, t1, t0, Gs]
  have e5 : t2 15 = Circuit.Component.bitsBE K v := by simp [t2]
  rw [e4, e5, Circuit.Component.length_bitsBE, out_step n N K Y l f hj _ (Circuit.Component.length_bitsBE _ _), ← outs_succ]
  funext i
  fin_cases i <;> simp [t2, t1, t0, Gs, List.drop_drop, Nat.add_mul, Nat.add_comm]

theorem copy_start :
    run (.prim (.copy 4 16)) (Function.update (SpH n N K X Y Hw) 11 l) =
      Function.update (Gs n N K X Y Hw l f 0) 5 (rp true (n * N)) := by
  funext i; fin_cases i <;> simp [SpH, Sp, Gs, outs]

theorem run_cleanup :
    run cleanup (Function.update (Gs n N K X Y Hw l f (n * N)) 5 []) =
      ofList [Wb n, Wb N, Wb K, Wb X, outs K Y l f (n * N)] := by
  funext i; fin_cases i <;> simp [cleanup, Gs]

/-- **The coefficient loop**: the output register holds the `K`-bit coefficients of the `n N`
blocks of `Y` coins; every tape from `5` on is blank. -/
theorem run_postMain {inner : Prog 20} {Rin : ℕ → ℕ} (hs : InnerSpec inner X Y K Hw f Rin)
    (hl : l.length = n * N * Y) :
    run (postMain inner) (Function.update (SpH n N K X Y Hw) 11 l) =
      ofList [Wb n, Wb N, Wb K, Wb X, outs K Y l f (n * N)] := by
  rw [postMain, run_seq, copy_start, run_seq,
    run_stage 5 _ (Gs n N K X Y Hw l f) (rp true (n * N)) fun j hj w => coef_step hs hl (by simpa using hj) w, List.length_replicate,
    run_cleanup]

/-! ### Running time -/

/-- The steps of `emit` with every sweep charged `M`. -/
def Re (M K : ℕ) : ℕ := 4 * (2 * M + 3) + (1 + if K = 0 then 1 else K * (6 * M + 11))

theorem cnt_coef {inner : Prog 20} {Rin : ℕ → ℕ} (hs : InnerSpec inner X Y K Hw f Rin)
    (hl : l.length = n * N * Y) {j : ℕ} (hj : j < n * N) (w : List Bool) (M : ℕ) :
    cnt M (coefBody inner) (Function.update (Gs n N K X Y Hw l f j) 5 w) =
      2 * M + 3 + (Rin M + Re M K) := by
  set t0 := Function.update (Gs n N K X Y Hw l f j) 5 w
  have hX : Y ≤ (l.drop (j * Y)).length := by
    simp only [List.length_drop, hl]
    have := Nat.mul_le_mul_right Y (show j + 1 ≤ n * N by omega)
    rw [Nat.add_mul] at this; omega
  have h1 : run (.prim (.copy 12 9)) t0 = Function.update t0 12 (rp false (K + 1)) := by
    simp [t0, Gs]
  have h2 := hs.hrun (Function.update t0 12 (rp false (K + 1))) (by simp [t0, Gs])
    (by simp [t0, Gs]) (by simp [t0, Gs]) (by simp) (by simp [t0, Gs]) (by simp [t0, Gs])
    (by simp [t0, Gs]) (by simp [t0, Gs]) (by simpa [t0, Gs] using hX)
  have hc : cnt M inner (Function.update t0 12 (rp false (K + 1))) = Rin M :=
    hs.hcnt M _ (by simp [t0, Gs])
  show cnt M (.prim _) t0 + (cnt M inner (run (.prim _) t0) +
    cnt M emit (run inner (run (.prim _) t0))) = _
  rw [h1, hc, h2]
  simp only [emit, cnt, Prim.pad, run_seq, run_copy, run_tail, run_clear]
  rw [cnt_shiftL]
  simp [t0, Gs, Re]
  ring

theorem cnt_loopMain {inner : Prog 20} {Rin : ℕ → ℕ} (hs : InnerSpec inner X Y K Hw f Rin)
    (hl : l.length = n * N * Y) (M : ℕ) :
    cnt M (.loop 5 (coefBody inner)) (Function.update (Gs n N K X Y Hw l f 0) 5 (rp true (n * N))) =
      1 + if n * N = 0 then 1 else n * N * (2 * M + 4 + (2 * M + 3 + (Rin M + Re M K))) := by
  rw [cnt_stage M 5 _ (Gs n N K X Y Hw l f) (rp true (n * N)) _ (fun j hj w => coef_step hs hl (by simpa using hj) w)
    fun j hj w => cnt_coef hs hl (by simpa using hj) w M]
  simp

/-- The largest word after the coins. -/
theorem maxLen_start {L : ℕ} (hl : l.length = n * N * Y) (hL : Lp n N K X ≤ L)
    (hY : n * N * Y ≤ L) (hH : Hw.length ≤ L) :
    maxLen (Function.update (SpH n N K X Y Hw) 11 l) ≤ L :=
  maxLen_update_le _ _ _ (maxLen_update_le _ _ _ (maxLen_update_le _ _ _ ((mp n N K X).trans hL)
    (by simpa using hY)) hH) (by rw [hl]; exact hY)

/-- **The time of the coefficient loop**: between `(n N (Y + K))²` and
`200 (n N (Y + K + 1) + 1) (L + 1)` for a bound `L` on the word lengths. -/
theorem time_postMain {inner : Prog 20} {Rin : ℕ → ℕ} (hs : InnerSpec inner X Y K Hw f Rin)
    (hl : l.length = n * N * Y) {L : ℕ} (hL : Lp n N K X ≤ L) (hY : n * N * Y ≤ L)
    (hH : Hw.length ≤ L) :
    exactTime (postMain inner) (Function.update (SpH n N K X Y Hw) 11 l) ≤
      200 * (n * N * (Y + K + 1) + 1) * (L + 1) ∧
    (n * N * (Y + K)) * (n * N * (Y + K)) ≤
      exactTime (postMain inner) (Function.update (SpH n N K X Y Hw) 11 l) := by
  set s := Function.update (SpH n N K X Y Hw) 11 l
  constructor
  · refine (exactTime_le_cnt _ _ (maxLe_of_noGrow _ (noGrow_postMain hs) s
      (maxLen_start hl hL hY hH))).trans ?_
    show cnt L (.prim _) s + (cnt L (.loop 5 _) (run (.prim _) s) + cnt L cleanup _) ≤ _
    rw [copy_start (f := f), cnt_loopMain hs hl]
    have hc : ∀ t, cnt L cleanup t = 15 * (2 * L + 3) := fun t => by
      simp only [cleanup, cnt, Prim.pad]; ring
    rw [hc]
    simp only [cnt, Prim.pad]
    have hR := hs.hi L
    have hRe : Re L K ≤ 8 * L + 14 + K * (6 * L + 11) := by
      unfold Re; split_ifs <;> omega
    have hite := ite_nil_le (rp true (n * N)) (2 * L + 4 + (2 * L + 3 + (Rin L + Re L K)))
    simp only [List.length_replicate, List.replicate_eq_nil_iff] at hite
    generalize hP : n * N = P at hite ⊢
    have hk : 2 * L + 4 + (2 * L + 3 + (Rin L + Re L K)) ≤ 61 * (Y + K + 1) * (L + 1) := by
      have : K * (6 * L + 11) ≤ 11 * K * (L + 1) := by nlinarith
      nlinarith
    have h3 : P * (2 * L + 4 + (2 * L + 3 + (Rin L + Re L K))) ≤ 61 * (P * (Y + K + 1)) * (L + 1) :=
      (Nat.mul_le_mul_left P hk).trans (le_of_eq (by ring))
    generalize P * (Y + K + 1) = A at h3 ⊢
    generalize (if P = 0 then 1 else P * (2 * L + 4 + (2 * L + 3 + (Rin L + Re L K)))) = I at hite ⊢
    generalize P * (2 * L + 4 + (2 * L + 3 + (Rin L + Re L K))) = J at hite h3
    nlinarith
  · by_cases h0 : n * N = 0
    · rw [h0]; simp
    have e : exactTime (.loop 5 (coefBody inner)) (Function.update (Gs n N K X Y Hw l f 0) 5
        (rp true (n * N))) ≤ exactTime (postMain inner) s := by
      rw [← copy_start (f := f)]
      exact (le_exactTime_seq_left _ _ _).trans (le_exactTime_seq_right _ _ _)
    have hcf : (Prog.loop 5 (coefBody inner)).CoinFree := by
      have := coinFree_postMain hs
      simp [Prog.CoinFree, Prog.coinFreeB, postMain] at this ⊢
      exact this.1
    have p10 : (Prog.loop 5 (coefBody inner)).Preserves 10 := by
      have := hs.pres10
      simp [Prog.Preserves, coefBody, emit, shiftL, push, sin, Prim.writes, this]
    have p16 : (Prog.loop 5 (coefBody inner)).Preserves 16 := by
      have := hs.pres16
      simp [Prog.Preserves, coefBody, emit, shiftL, push, sin, Prim.writes, this]
    set s0 := Function.update (Gs n N K X Y Hw l f 0) 5 (rp true (n * N))
    have m10 := maxGe_of_preserves _ hcf p10 s0
    have m16 := maxGe_of_preserves _ hcf p16 s0
    have e10 : (s0 10).length = n * N * Y := by simp [s0, Gs]
    have e16 : (s0 16).length = n * N * K := by simp [s0, Gs]
    rw [e10] at m10
    rw [e16] at m16
    have g10 := cnt_le_exactTime _ _ m10
    have g16 := cnt_le_exactTime _ _ m16
    rw [cnt_loopMain hs hl, if_neg h0] at g10 g16
    have re : ∀ m, K * (2 * m) ≤ Re m K := fun m => by
      have : K * (2 * m) ≤ K * (6 * m + 11) := Nat.mul_le_mul_left _ (by omega)
      unfold Re; split_ifs with hK
      · subst hK; simp
      · omega
    have l10 := hs.lo (n * N * Y)
    have l16 := hs.lo (n * N * K)
    have r10 := re (n * N * Y)
    have r16 := re (n * N * K)
    generalize hP : n * N = P at g10 g16 l10 l16 r10 r16 h0 ⊢
    generalize exactTime (.loop 5 (coefBody inner)) s0 = E at e g10 g16
    have k10 : P * (Y * (2 * (P * Y)) + K * (2 * (P * Y))) ≤ E := by
      refine le_trans (Nat.mul_le_mul_left P (show Y * (2 * (P * Y)) + K * (2 * (P * Y)) ≤
        2 * (P * Y) + 4 + (2 * (P * Y) + 3 + (Rin (P * Y) + Re (P * Y) K)) by omega)) ?_
      omega
    have k16 : P * (Y * (2 * (P * K)) + K * (2 * (P * K))) ≤ E := by
      refine le_trans (Nat.mul_le_mul_left P (show Y * (2 * (P * K)) + K * (2 * (P * K)) ≤
        2 * (P * K) + 4 + (2 * (P * K) + 3 + (Rin (P * K) + Re (P * K) K)) by omega)) ?_
      omega
    have eq : P * (Y * (2 * (P * Y)) + K * (2 * (P * Y))) + P * (Y * (2 * (P * K)) +
        K * (2 * (P * K))) = 2 * (P * (Y + K) * (P * (Y + K))) := by ring
    omega

end SigabaNeo.ComponentMachines.Sampler
