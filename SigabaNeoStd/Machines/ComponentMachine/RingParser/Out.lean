import SigabaNeoStd.Machines.ComponentMachine.RingParser.OutPass

/-!
# The output phase of the `ParseInst` machine

`OutTM.blk : Prog 27` writes the six port words of the parser from the coefficient registers
`a`, the value registers `v` and the verdict `ok`. Tapes (see `OutFmt`):

| tape | at the start | at the end |
|------|--------------|------------|
| `0 … 5` | blank | the words of the ports `aB, vB, ad, vd, aH, vH` |
| `6` | `a.flatten` (`R · N` registers of `K` bits, row-major) | blank |
| `7` | `v.flatten` | blank |
| `8` | `[ok]` | blank |
| `9 … 14` | `1^N, 1^K, 1^Kp, 1^(mb + K), 1^(2b), 1^R` | unchanged |
| `15 … 26` | blank (scratch) | blank |

with `R = mb + K + 1 + K · 2b + K · 2b`. Port `p` gets
`((portRegs mb K b N a v).getD p []).flatMap (fun x => Component.bitsBE Kp (if ok then lsbVal x else 0))`
(`run_blk`).

The block runs `onePass` on `a`, then on `v` (format every register: reverse it, shift it into a
`Kp`-bit zero register, append; transpose the helper rows by rotations), moves the words to their
tapes, and masks them with `ok` (`condCarry` with `keepOp`/`zeroOp`, both branches with the same
skeleton). It is oblivious (`obl_blk`): the word lengths and the time depend only on the lengths of
the unary words.

No word is longer than `M` if `R · N · (K + Kp) < M` and tape `14` fits (`maxLe_blk`).

Time: `L · M ≤ cnt M blk s ≤ 15 · (L + 1) · (M + 1)` with the explicit step count
`L = oe₁ mb K b N Kp` (`cnt_blk`), and
`R · N · (K + Kp) ≤ L ≤ 100 · (R · N · (K + Kp) + K · (2b) · (2b) · N · (Kp + 1))` for
`1 ≤ K, N` (`oe₁_ge`, `oe₁_le`); the second term is the transpose, which rotates every helper bit
`Θ(b)` times.
-/

namespace SigabaNeo.ComponentMachines.RingParser

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

namespace OutTM

/-- Move the words of a pass to the tapes `p, q, r`; clear `O1, O2, O3`. -/
def moveOut (p q r : Fin 27) : Prog 27 :=
  .seq (.prim (.copy p 16)) (.seq (.prim (.copy q 17)) (.seq (.prim (.copy r 18))
    (.seq (.prim (.clear 16)) (.seq (.prim (.clear 17)) (.prim (.clear 18))))))

/-- `X := src`, `src := []`. -/
def preX (src : Fin 27) : Prog 27 := .seq (.prim (.copy 15 src)) (.prim (.clear src))

/-- A pass over the registers on `src`, with outputs on `p, q, r`. -/
def pass (src p q r : Fin 27) : Prog 27 := .seq (preX src) (.seq onePass (moveOut p q r))

/-- Keep the word on `o` if `ok`, else zero it. -/
def maskB (o : Fin 27) : Prog 27 := Words.condCarry 8 o o keepOp zeroOp

/-- Mask the six ports, clear `[ok]`. -/
def mask : Prog 27 :=
  .seq (maskB 0) (.seq (maskB 1) (.seq (maskB 2) (.seq (maskB 3) (.seq (maskB 4)
    (.seq (maskB 5) (.prim (.clear 8)))))))

/-- **The output phase.** -/
def blk : Prog 27 := .seq (pass 6 0 2 4) (.seq (pass 7 1 3 5) mask)

theorem wf_blk : blk.WF := wf_of_wfB (by decide)
theorem coinFree_blk : blk.CoinFree := rfl

theorem obl_maskB (o : Fin 27) : (maskB o).Obl := Words.obl_condCarry _ _ _ _ _

theorem obl_blk : blk.Obl := by
  refine .seq (obl_of_noBitB rfl) (.seq (obl_of_noBitB rfl) ?_)
  exact .seq (obl_maskB _) (.seq (obl_maskB _) (.seq (obl_maskB _) (.seq (obl_maskB _)
    (.seq (obl_maskB _) (.seq (obl_maskB _) (.prim _))))))

/-! ### Correctness -/

/-- The hypotheses on the store at the start. -/
structure BlkIn (mb K b N Kp : ℕ) (a v : List (List Bool)) (ok : Bool) (s : Store 27) : Prop where
  regsA : ∀ x ∈ a, x.length = K
  regsV : ∀ x ∈ v, x.length = K
  lenA : a.length = (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N
  lenV : v.length = (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N
  hK : 1 ≤ K
  out : ∀ i : Fin 27, i.val < 6 → s i = []
  A : s 6 = a.flatten
  V : s 7 = v.flatten
  OK : s 8 = [ok]
  uN : (s 9).length = N
  uK : (s 10).length = K
  uKp : (s 11).length = Kp
  umk : (s 12).length = mb + K
  ub : (s 13).length = 2 * b
  blank : ∀ i : Fin 27, 15 ≤ i.val → s i = []

/-- The word of a list of registers in a port, masked with `ok`. -/
def maskW (Kp : ℕ) (ok : Bool) (l : List (List Bool)) : List Bool :=
  l.flatMap fun x => Circuit.Component.bitsBE Kp (if ok then lsbVal x else 0)

theorem bitsBE_zero (w : ℕ) : Circuit.Component.bitsBE w 0 = List.replicate w false := by
  have : (Nat.testBit 0) = fun _ => false := funext Nat.zero_testBit
  simp only [Circuit.Component.bitsBE, this]
  rw [List.map_const', List.length_range, List.reverse_replicate]

theorem maskW_eq (Kp : ℕ) (ok : Bool) (l : List (List Bool)) :
    (if ok = true then l.flatMap (fmtW Kp) else List.replicate (l.flatMap (fmtW Kp)).length false)
      = maskW Kp ok l := by
  cases ok
  · simp only [Bool.false_eq_true, ite_false, maskW, bitsBE_zero, length_flatMap_fmtW]
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.flatMap_cons, ← ih, List.length_cons, Nat.succ_mul, Nat.add_comm,
        List.replicate_add]
  · rfl

/-- The port words. -/
def outW (mb K b N Kp : ℕ) (a v : List (List Bool)) (ok : Bool) (p : ℕ) : List Bool :=
  maskW Kp ok ((portRegs mb K b N a v).getD p [])

theorem run_preX (src : Fin 27) (s : Store 27) :
    run (preX src) s = Function.update (Function.update s 15 (s src)) src [] := rfl

theorem passIn_of {mb K b N Kp : ℕ} {a : List (List Bool)} {s : Store 27} (src : Fin 27)
    (hsrc : s src = a.flatten) (hs9 : src.val < 9)
    (regs : ∀ x ∈ a, x.length = K) (len : a.length = (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N)
    (hK : 1 ≤ K) (blank : ∀ i : Fin 27, 15 ≤ i.val → s i = []) (uN : (s 9).length = N)
    (uK : (s 10).length = K) (uKp : (s 11).length = Kp) (umk : (s 12).length = mb + K)
    (ub : (s 13).length = 2 * b) :
    PassIn mb K b N Kp a (run (preX src) s) := by
  have hne : ∀ i : Fin 27, 9 ≤ i.val → i ≠ src := fun i hi e => by subst e; omega
  have hsrc15 : (15 : Fin 27) ≠ src := hne 15 (by simp)
  rw [run_preX]
  refine ⟨regs, len, hK, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne hsrc15, Function.update_self, hsrc]
  · intro i hi
    have h15 : i ≠ 15 := fun e => by subst e; simp at hi
    rw [Function.update_of_ne (hne i (by omega)), Function.update_of_ne h15, blank i (by omega)]
  · rw [Function.update_of_ne (hne 9 (by simp)), Function.update_of_ne (by decide)]; exact uN
  · rw [Function.update_of_ne (hne 10 (by simp)), Function.update_of_ne (by decide)]; exact uK
  · rw [Function.update_of_ne (hne 11 (by simp)), Function.update_of_ne (by decide)]; exact uKp
  · rw [Function.update_of_ne (hne 12 (by simp)), Function.update_of_ne (by decide)]; exact umk
  · rw [Function.update_of_ne (hne 13 (by simp)), Function.update_of_ne (by decide)]; exact ub

/-- The store after the first pass. -/
theorem run_pass1 {mb K b N Kp : ℕ} {a v : List (List Bool)} {ok : Bool} {s : Store 27}
    (h : BlkIn mb K b N Kp a v ok s) :
    run (pass 6 0 2 4) s = Function.update (Function.update (Function.update
      (Function.update s 6 []) 0 ((portW mb K b N Kp a).getD 0 [])) 2
      ((portW mb K b N Kp a).getD 1 [])) 4 ((portW mb K b N Kp a).getD 2 []) := by
  have hp := passIn_of (Kp := Kp) 6 h.A (by simp) h.regsA h.lenA h.hK h.blank h.uN h.uK h.uKp
    h.umk h.ub
  rw [pass, run_seq, run_seq, run_onePass hp]
  have b15 := h.blank 15 (by simp)
  have b16 := h.blank 16 (by simp)
  have b17 := h.blank 17 (by simp)
  have b18 := h.blank 18 (by simp)
  funext x
  simp only [moveOut, run_preX, run_seq, run_copy, run_clear]
  fin_cases x <;> simp [b15, b16, b17, b18]

/-- The hypotheses of the second pass. -/
theorem passIn2 {mb K b N Kp : ℕ} {a v : List (List Bool)} {ok : Bool} {s : Store 27}
    (h : BlkIn mb K b N Kp a v ok s) (s1 : Store 27) (h7 : s1 7 = s 7)
    (hu : ∀ i : Fin 27, 9 ≤ i.val → s1 i = s i) :
    PassIn mb K b N Kp v (run (preX 7) s1) :=
  passIn_of (Kp := Kp) (s := s1) 7 (h7.trans h.V) (by simp) h.regsV h.lenV h.hK
    (fun i hi => (hu i (by omega)).trans (h.blank i hi))
    ((hu 9 (by simp)) ▸ h.uN) ((hu 10 (by simp)) ▸ h.uK) ((hu 11 (by simp)) ▸ h.uKp)
    ((hu 12 (by simp)) ▸ h.umk) ((hu 13 (by simp)) ▸ h.ub)

/-- The first pass leaves the tapes `7, 9, 10, …` alone. -/
theorem pass1_frame {mb K b N Kp : ℕ} {a v : List (List Bool)} {ok : Bool} {s : Store 27}
    (h : BlkIn mb K b N Kp a v ok s) :
    (run (pass 6 0 2 4) s) 7 = s 7 ∧
      ∀ i : Fin 27, 9 ≤ i.val → (run (pass 6 0 2 4) s) i = s i := by
  rw [run_pass1 h]
  refine ⟨by simp, fun i hi => ?_⟩
  have h6 : i ≠ 6 := fun e => by subst e; simp at hi
  have h0 : i ≠ 0 := fun e => by subst e; simp at hi
  have h2 : i ≠ 2 := fun e => by subst e; simp at hi
  have h4 : i ≠ 4 := fun e => by subst e; simp at hi
  simp [Function.update_of_ne h6, Function.update_of_ne h0, Function.update_of_ne h2,
    Function.update_of_ne h4]

/-- The store after the second pass. -/
theorem run_pass2 {mb K b N Kp : ℕ} {a v : List (List Bool)} {ok : Bool} {s : Store 27}
    (h : BlkIn mb K b N Kp a v ok s) (s1 : Store 27) (h7 : s1 7 = s 7)
    (hu : ∀ i : Fin 27, 9 ≤ i.val → s1 i = s i) :
    run (pass 7 1 3 5) s1 = Function.update (Function.update (Function.update
      (Function.update s1 7 []) 1 ((portW mb K b N Kp v).getD 0 [])) 3
      ((portW mb K b N Kp v).getD 1 [])) 5 ((portW mb K b N Kp v).getD 2 []) := by
  have hp := passIn2 h s1 h7 hu
  rw [pass, run_seq, run_seq, run_onePass hp]
  have b15 := (hu 15 (by simp)).trans (h.blank 15 (by simp))
  have b16 := (hu 16 (by simp)).trans (h.blank 16 (by simp))
  have b17 := (hu 17 (by simp)).trans (h.blank 17 (by simp))
  have b18 := (hu 18 (by simp)).trans (h.blank 18 (by simp))
  funext x
  simp only [moveOut, run_preX, run_seq, run_copy, run_clear]
  fin_cases x <;> simp [b15, b16, b17, b18]

/-- **The output phase** writes the six masked port words. -/
theorem run_blk {mb K b N Kp : ℕ} {a v : List (List Bool)} {ok : Bool} {s : Store 27}
    (h : BlkIn mb K b N Kp a v ok s) :
    run blk s = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update (Function.update s
        6 []) 7 []) 8 []) 0 (outW mb K b N Kp a v ok 0)) 1 (outW mb K b N Kp a v ok 1)) 2
        (outW mb K b N Kp a v ok 2)) 3 (outW mb K b N Kp a v ok 3)) 4
        (outW mb K b N Kp a v ok 4)) 5 (outW mb K b N Kp a v ok 5) := by
  rw [blk, run_seq, run_seq, run_pass2 h _ (pass1_frame h).1 (pass1_frame h).2, run_pass1 h]
  have o0 := h.out 0 (by simp)
  have o1 := h.out 1 (by simp)
  have o2 := h.out 2 (by simp)
  have o3 := h.out 3 (by simp)
  have o4 := h.out 4 (by simp)
  have o5 := h.out 5 (by simp)
  have hok := h.OK
  funext x
  simp only [mask, maskB, run_seq, Words.run_condCarry, run_clear, carryOp_keepOp,
    carryOp_zeroOp_snd]
  fin_cases x <;> simp [hok, hd, outW, portRegs, portW, ← maskW_eq]

/-! ### Longest words -/

theorem length_flatMap_le {α β : Type} (n : ℕ) : ∀ (l : List α) (f : α → List β),
    (∀ x ∈ l, (f x).length ≤ n) → (l.flatMap f).length ≤ l.length * n
  | [], _, _ => by simp
  | x :: l, f, h => by
    have h1 := h x (by simp)
    have h2 := length_flatMap_le n l f (fun y hy => h y (by simp [hy]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    nlinarith

theorem length_rowAt_le (N : ℕ) (l : List (List Bool)) (r : ℕ) : (rowAt N l r).length ≤ N := by
  simp [rowAt]

theorem length_hOrder_le (mb K b N : ℕ) (l : List (List Bool)) :
    (hOrder mb K b N l).length ≤ 2 * b * (2 * (K * N)) := by
  unfold hOrder
  refine (length_flatMap_le (2 * (K * N)) _ _ fun j _ => ?_).trans (by simp)
  refine (length_flatMap_le (K * N) _ _ fun base _ => ?_).trans (by simp)
  exact (length_flatMap_le N _ _ fun i _ => length_rowAt_le N l _).trans (by simp)

/-- Every word of a pass has at most `R N Kp` bits. -/
theorem length_portW_le {mb K b N Kp : ℕ} {a : List (List Bool)}
    (hl : a.length = (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N) (i : ℕ) :
    ((portW mb K b N Kp a).getD i []).length ≤
      (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N * Kp := by
  have hle : ∀ l : List (List Bool), l.length ≤ (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N →
      (l.flatMap (fmtW Kp)).length ≤ (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N * Kp :=
    fun l hl' => by rw [length_flatMap_fmtW]; exact Nat.mul_le_mul_right _ hl'
  match i with
  | 0 => exact hle _ (by rw [List.length_take, hl]; exact min_le_right _ _)
  | 1 => exact hle _ ((length_rowAt_le N a _).trans (Nat.le_mul_of_pos_left _ (by omega)))
  | 2 =>
    refine hle _ ((length_hOrder_le mb K b N a).trans ?_)
    rw [show 2 * b * (2 * (K * N)) = (K * (2 * b) + K * (2 * b)) * N by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  | n + 3 => simp [portW]

theorem lenLe_preX {M : ℕ} (src : Fin 27) {t : Store 27} (hL : LenLe M t) :
    LenLe M (run (preX src) t) := by
  rw [run_preX]; exact (hL.update _ (hL src)).update _ (by simp)

/-- A pass whose words fit into `M`. -/
theorem maxLe_pass {M mb K b N Kp : ℕ} {a : List (List Bool)} (src p q r : Fin 27)
    {t : Store 27} (hp : PassIn mb K b N Kp a (run (preX src) t)) (hN1 : 1 ≤ N)
    (hL : LenLe M t) (hM : (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N * Kp + 1 ≤ M) :
    MaxLe M (pass src p q r) t := by
  have hL1 := lenLe_preX src hL
  have hw := length_portW_le (Kp := Kp) hp.len
  refine ⟨maxLe_of_noGrow (preX src) rfl _ hL.maxLen, maxLe_onePass hp hN1 hL1 hM,
    maxLe_of_noGrow (moveOut p q r) rfl _ ?_⟩
  rw [run_onePass hp]
  exact (((hL1.update _ (by simp)).update _ (by have := hw 0; omega)).update _
    (by have := hw 1; omega)).update _ (by have := hw 2; omega) |>.maxLen

/-- **No word of the output phase is longer than `M`**, for `M > R N (K + Kp)` and `M` at least
the length of tape `14`. -/
theorem maxLe_blk {M mb K b N Kp : ℕ} {a v : List (List Bool)} {ok : Bool} {s : Store 27}
    (h : BlkIn mb K b N Kp a v ok s) (hN1 : 1 ≤ N)
    (hM : (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N * (K + Kp) + 1 ≤ M)
    (h14 : (s 14).length ≤ M) : MaxLe M blk s := by
  set R := mb + K + 1 + K * (2 * b) + K * (2 * b) with hR
  have hK := h.hK
  have hRK : R * N * K + 1 ≤ M :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1) hM
  have hRKp : R * N * Kp + 1 ≤ M :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1) hM
  have hR1 : mb + K + 2 * b ≤ R * N * K := by
    have : mb + K + 2 * b ≤ R := by rw [hR]; nlinarith
    have : R ≤ R * N := Nat.le_mul_of_pos_right _ hN1
    have : R * N ≤ R * N * K := Nat.le_mul_of_pos_right _ hK
    omega
  have hN : N ≤ R * N * K := by
    have : N ≤ R * N := Nat.le_mul_of_pos_left _ (by omega)
    have : R * N ≤ R * N * K := Nat.le_mul_of_pos_right _ hK
    omega
  have hKp : Kp ≤ R * N * Kp := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hN1)
  have hfl : ∀ l : List (List Bool), (∀ x ∈ l, x.length = K) → l.length = R * N →
      l.flatten.length = R * N * K := fun l hr hl => by rw [length_flatten_regs l hr, hl]
  have hL : LenLe M s := by
    intro i
    by_cases hi : 15 ≤ i.val
    · rw [h.blank i hi]; simp
    by_cases hi6 : i.val < 6
    · rw [h.out i hi6]; simp
    have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by
      omega
    rcases this with e | e | e | e | e | e | e | e | e <;> subst e
    · rw [h.A, hfl a h.regsA h.lenA]; omega
    · rw [h.V, hfl v h.regsV h.lenV]; omega
    · rw [h.OK]; simp; omega
    · rw [h.uN]; omega
    · rw [h.uK]; omega
    · rw [h.uKp]; omega
    · rw [h.umk]; omega
    · rw [h.ub]; omega
    · exact h14
  have hw : ∀ i, ((portW mb K b N Kp a).getD i []).length ≤ R * N * Kp :=
    length_portW_le h.lenA
  have hwv : ∀ i, ((portW mb K b N Kp v).getD i []).length ≤ R * N * Kp :=
    length_portW_le h.lenV
  have hL1 : LenLe M (run (pass 6 0 2 4) s) := by
    rw [run_pass1 h]
    exact (((hL.update _ (by simp)).update _ (by have := hw 0; omega)).update _
      (by have := hw 1; omega)).update _ (by have := hw 2; omega)
  have hL2 : LenLe M (run (pass 7 1 3 5) (run (pass 6 0 2 4) s)) := by
    rw [run_pass2 h _ (pass1_frame h).1 (pass1_frame h).2]
    exact (((hL1.update _ (by simp)).update _ (by have := hwv 0; omega)).update _
      (by have := hwv 1; omega)).update _ (by have := hwv 2; omega)
  refine ⟨maxLe_pass 6 0 2 4 (passIn_of (Kp := Kp) 6 h.A (by simp) h.regsA h.lenA h.hK h.blank
      h.uN h.uK h.uKp h.umk h.ub) hN1 hL hRKp,
    maxLe_pass 7 1 3 5 (passIn2 h _ (pass1_frame h).1 (pass1_frame h).2) hN1 hL1 hRKp,
    maxLe_of_noGrow mask rfl _ hL2.maxLen⟩

/-! ### Time -/

theorem keepU_preX (src : Fin 27) (h : src.val < 9) : KeepU (preX src) := by
  refine ⟨rfl, ?_⟩
  have h9 : src ≠ 9 := fun e => by subst e; simp at h
  have h10 : src ≠ 10 := fun e => by subst e; simp at h
  have h11 : src ≠ 11 := fun e => by subst e; simp at h
  have h12 : src ≠ 12 := fun e => by subst e; simp at h
  have h13 : src ≠ 13 := fun e => by subst e; simp at h
  simp [preX, Prog.preservesB, Prim.writes, h9.symm, h10.symm, h11.symm, h12.symm, h13.symm]

theorem bnd_pass (M : ℕ) {mb K b N Kp : ℕ} (src p q r : Fin 27) (hs9 : src.val < 9) (s : Store 27)
    (hs : UQ N K Kp (mb + K) (2 * b) s) :
    Bnd M (pass src p q r) s (2 + (pe₁ mb K b N Kp + 6)) (2 + (pe₂ mb K b N Kp + 6)) := by
  have h1 := hs.run (keepU_preX src hs9)
  have h2 := h1.run keepU_onePass
  refine ((Bnd.prim M _ s).seq (Bnd.prim M _ _)).seq ((bnd_onePass M _ h1).seq ?_)
  exact (Bnd.prim M _ _).seq ((Bnd.prim M _ _).seq ((Bnd.prim M _ _).seq ((Bnd.prim M _ _).seq
    ((Bnd.prim M _ _).seq (Bnd.prim M _ _)))))

theorem bnd_maskB (M : ℕ) (o : Fin 27) (s : Store 27) : Bnd M (maskB o) s 1 2 :=
  Bnd.ifBit (Bnd.prim M _ s) (Bnd.prim M _ s)

theorem bnd_mask (M : ℕ) (s : Store 27) : Bnd M mask s 7 13 :=
  (bnd_maskB M 0 s).seq ((bnd_maskB M 1 _).seq ((bnd_maskB M 2 _).seq ((bnd_maskB M 3 _).seq
    ((bnd_maskB M 4 _).seq ((bnd_maskB M 5 _).seq (Bnd.prim M _ _))))))

/-- The primitive counts of the output phase. -/
def oe₁ (mb K b N Kp : ℕ) : ℕ := 2 * (2 + (pe₁ mb K b N Kp + 6)) + 7
def oe₂ (mb K b N Kp : ℕ) : ℕ := 2 * (2 + (pe₂ mb K b N Kp + 6)) + 13

theorem bnd_blk (M : ℕ) {mb K b N Kp : ℕ} (s : Store 27) (hs : UQ N K Kp (mb + K) (2 * b) s) :
    Bnd M blk s (oe₁ mb K b N Kp) (oe₂ mb K b N Kp) := by
  have k1 : KeepU (pass 6 0 2 4) := ⟨rfl, rfl⟩
  exact ((bnd_pass M 6 0 2 4 (by decide) s hs).seq ((bnd_pass M 7 1 3 5 (by decide) _
    (hs.run k1)).seq (bnd_mask M _))).congr (by unfold oe₁; ring) (by unfold oe₂; ring)

theorem mul3 {x y : ℕ} (n : ℕ) (h : x ≤ 3 * y) : n * x ≤ 3 * (n * y) := by
  rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left n h

theorem fe_le (K Kp : ℕ) : fe₂ K Kp ≤ 3 * fe₁ K Kp := by unfold fe₁ fe₂; omega

theorem be_le (N Kp : ℕ) : be₂ N Kp ≤ 3 * be₁ N Kp := by
  have := mul3 N (show 4 + 4 * Kp ≤ 3 * (2 + 3 * Kp) by omega)
  unfold be₁ be₂; omega

theorem re_le (N Kp b2 : ℕ) : re₂ N Kp b2 ≤ 3 * re₁ N Kp b2 := by
  have hb := be_le N Kp
  have := mul3 (b2 - 1) (show 1 + be₂ N Kp ≤ 3 * (1 + be₁ N Kp) by omega)
  unfold re₁ re₂; omega

theorem ce_le (N K Kp b2 : ℕ) : ce₂ N K Kp b2 ≤ 3 * ce₁ N K Kp b2 := by
  have hr := re_le N Kp b2
  have := mul3 K (show 1 + re₂ N Kp b2 ≤ 3 * (1 + re₁ N Kp b2) by omega)
  unfold ce₁ ce₂; omega

theorem te_le (N K Kp b2 : ℕ) : te₂ N K Kp b2 ≤ 3 * te₁ N K Kp b2 := by
  have hb := be_le N Kp
  have hc := ce_le N K Kp b2
  have h1 := mul3 b2 (show 1 + be₂ N Kp ≤ 3 * (1 + be₁ N Kp) by omega)
  have h2 := mul3 K (show 1 + (3 + b2 * (1 + be₂ N Kp)) ≤ 3 * (1 + (1 + b2 * (1 + be₁ N Kp)))
    by omega)
  have h3 := mul3 b2 (show 1 + (ce₂ N K Kp b2 + (ce₂ N K Kp b2 + be₂ N Kp)) ≤
    3 * (1 + (ce₁ N K Kp b2 + (ce₁ N K Kp b2 + be₁ N Kp))) by omega)
  unfold te₁ te₂; omega

theorem pe_le (mb K b N Kp : ℕ) : pe₂ mb K b N Kp ≤ 3 * pe₁ mb K b N Kp := by
  have hf := fe_le K Kp
  have ht := te_le N K Kp (2 * b)
  have a1 := mul3 N (show 1 + fe₂ K Kp ≤ 3 * (1 + fe₁ K Kp) by omega)
  have a2 := mul3 (mb + K) (show 1 + (1 + (2 + N * (1 + fe₂ K Kp))) ≤
    3 * (1 + (1 + N * (1 + fe₁ K Kp))) by omega)
  have a3 := mul3 N (show 1 + (fe₂ K Kp + fe₂ K Kp) ≤ 3 * (1 + (fe₁ K Kp + fe₁ K Kp)) by omega)
  have a4 := mul3 (2 * b) (show 1 + (1 + (2 + N * (1 + (fe₂ K Kp + fe₂ K Kp)))) ≤
    3 * (1 + (1 + N * (1 + (fe₁ K Kp + fe₁ K Kp)))) by omega)
  have a5 := mul3 K (show 1 + (1 + (2 + 2 * b * (1 + (1 + (2 + N * (1 + (fe₂ K Kp +
      fe₂ K Kp))))))) ≤ 3 * (1 + (1 + 2 * b * (1 + (1 + N * (1 + (fe₁ K Kp + fe₁ K Kp)))))) by
    omega)
  unfold pe₁ pe₂; omega

theorem oe_le (mb K b N Kp : ℕ) : oe₂ mb K b N Kp ≤ 3 * oe₁ mb K b N Kp := by
  have := pe_le mb K b N Kp
  unfold oe₁ oe₂; omega

/-- The step count `oe₁` covers every bit of the registers in every format. -/
theorem oe₁_ge (mb K b N Kp : ℕ) :
    (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N * (K + Kp) ≤ oe₁ mb K b N Kp := by
  have hf : K + Kp ≤ fe₁ K Kp := by unfold fe₁; omega
  have a1 := Nat.mul_le_mul_left N (show K + Kp ≤ 1 + fe₁ K Kp by omega)
  have a2 := Nat.mul_le_mul_left (mb + K) (show N * (K + Kp) ≤ 1 + (1 + N * (1 + fe₁ K Kp)) by
    omega)
  have a3 := Nat.mul_le_mul_left N (show 2 * (K + Kp) ≤ 1 + (fe₁ K Kp + fe₁ K Kp) by omega)
  have a4 := Nat.mul_le_mul_left (2 * b) (show N * (2 * (K + Kp)) ≤
    1 + (1 + N * (1 + (fe₁ K Kp + fe₁ K Kp))) by omega)
  have a5 := Nat.mul_le_mul_left K (show 2 * b * (N * (2 * (K + Kp))) ≤
    1 + (1 + 2 * b * (1 + (1 + N * (1 + (fe₁ K Kp + fe₁ K Kp))))) by omega)
  have e : (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N * (K + Kp) =
      (mb + K) * (N * (K + Kp)) + N * (K + Kp) + K * (2 * b * (N * (2 * (K + Kp)))) := by ring
  rw [e]; clear e
  unfold oe₁ pe₁; omega

/-- **Time of the output phase**: with `L = oe₁ mb K b N Kp ≥ R N (K + Kp)` (`oe₁_ge`),
`L · M ≤ cnt M blk s ≤ 15 (L + 1) (M + 1)`. -/
theorem cnt_blk (M : ℕ) {mb K b N Kp : ℕ} {a v : List (List Bool)} {ok : Bool} {s : Store 27}
    (h : BlkIn mb K b N Kp a v ok s) :
    oe₁ mb K b N Kp * M ≤ cnt M blk s ∧
      cnt M blk s ≤ 15 * (oe₁ mb K b N Kp + 1) * (M + 1) := by
  have hb := bnd_blk M s (mb := mb) (K := K) (b := b) (N := N) (Kp := Kp)
    ⟨h.uN, h.uK, h.uKp, h.umk, h.ub⟩
  have he := oe_le mb K b N Kp
  obtain ⟨h1, h2⟩ := hb
  constructor
  · nlinarith
  · calc cnt M blk s ≤ (2 * M + 5) * oe₂ mb K b N Kp := h2
      _ ≤ (5 * (M + 1)) * (3 * (oe₁ mb K b N Kp + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      _ = 15 * (oe₁ mb K b N Kp + 1) * (M + 1) := by ring

theorem mulk {x y : ℕ} (n k : ℕ) (h : x ≤ k * y) : n * x ≤ k * (n * y) := by
  rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left n h

theorem mul_aff {x y : ℕ} (n p q : ℕ) (h : x ≤ p + q * y) : n * x ≤ p * n + q * (n * y) :=
  calc n * x ≤ n * (p + q * y) := Nat.mul_le_mul_left n h
    _ = p * n + q * (n * y) := by ring

theorem mul_add2 {x y z : ℕ} (n p q : ℕ) (h : x ≤ p * y + q * z) :
    n * x ≤ p * (n * y) + q * (n * z) :=
  calc n * x ≤ n * (p * y + q * z) := Nat.mul_le_mul_left n h
    _ = p * (n * y) + q * (n * z) := by ring

/-- `oe₁` is at most a constant times `R N (K + Kp) + K (2b)² N (Kp + 1)`: the formats plus the
transpose. -/
theorem oe₁_le (mb K b N Kp : ℕ) (hK : 1 ≤ K) (hN : 1 ≤ N) :
    oe₁ mb K b N Kp ≤ 100 * ((mb + K + 1 + K * (2 * b) + K * (2 * b)) * N * (K + Kp) +
      K * (2 * b) * (2 * b) * N * (Kp + 1)) := by
  unfold oe₁ pe₁ te₁ ce₁ re₁
  generalize hB : N * (Kp + 1) = B
  generalize hY : N * (K + Kp) = Y
  have hB1 : 1 ≤ B := hB ▸ Nat.mul_pos hN (by omega)
  have hBY : B ≤ Y := hB ▸ hY ▸ Nat.mul_le_mul_left N (by omega)
  have hY1 : 1 ≤ Y := le_trans hB1 hBY
  have e : (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N * (K + Kp) +
      K * (2 * b) * (2 * b) * N * (Kp + 1) =
      (mb + K) * (N * (K + Kp)) + N * (K + Kp) + 2 * (K * (2 * b * (N * (K + Kp)))) +
        2 * b * (K * (2 * b * (N * (Kp + 1)))) := by ring
  rw [e, hB, hY]; clear e
  generalize 2 * b = c
  -- the transpose
  have s1 : be₁ N Kp ≤ 3 * B := by
    rw [← hB]; unfold be₁
    have := mulk N 3 (show 2 + 3 * Kp ≤ 3 * (Kp + 1) by omega)
    nlinarith
  have hd : (c - 1) * (1 + be₁ N Kp) ≤ c * (1 + be₁ N Kp) :=
    Nat.mul_le_mul_right _ (Nat.sub_le c 1)
  have hc : c * (1 + be₁ N Kp) ≤ 4 * (c * B) := mulk c 4 (by omega)
  have s3 : K * (1 + (be₁ N Kp + (2 + (c - 1) * (1 + be₁ N Kp)))) ≤
      6 * (K * B) + 4 * (K * (c * B)) := mul_add2 K 6 4 (by omega)
  have hKB : 1 ≤ K * B := Nat.mul_pos hK hB1
  have hKB' : 3 * B ≤ 3 * (K * B) := Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left _ hK)
  have s4 : K * (1 + (1 + c * (1 + be₁ N Kp))) ≤ 2 * K + 4 * (K * (c * B)) :=
    mul_aff K 2 4 (by omega)
  have s5 : c * (1 + ((1 + K * (1 + (be₁ N Kp + (2 + (c - 1) * (1 + be₁ N Kp))))) +
      ((1 + K * (1 + (be₁ N Kp + (2 + (c - 1) * (1 + be₁ N Kp))))) + be₁ N Kp))) ≤
      18 * (c * (K * B)) + 8 * (c * (K * (c * B))) := mul_add2 c 18 8 (by omega)
  have hcomm : c * (K * B) = K * (c * B) := Nat.mul_left_comm _ _ _
  -- the formats
  have hf : 1 + fe₁ K Kp ≤ 13 * (K + Kp) := by unfold fe₁; omega
  have f1 : N * (1 + fe₁ K Kp) ≤ 13 * Y := hY ▸ mulk N 13 hf
  have f2 : N * (1 + (fe₁ K Kp + fe₁ K Kp)) ≤ 26 * Y := hY ▸ mulk N 26 (by omega)
  have f3 : (mb + K) * (1 + (1 + N * (1 + fe₁ K Kp))) ≤ 15 * ((mb + K) * Y) :=
    mulk (mb + K) 15 (by omega)
  have f4 : c * (1 + (1 + N * (1 + (fe₁ K Kp + fe₁ K Kp)))) ≤ 28 * (c * Y) :=
    mulk c 28 (by omega)
  have f5 : K * (1 + (1 + c * (1 + (1 + N * (1 + (fe₁ K Kp + fe₁ K Kp)))))) ≤
      2 * K + 28 * (K * (c * Y)) := mul_aff K 2 28 (by omega)
  have g1 : mb + K ≤ (mb + K) * Y := Nat.le_mul_of_pos_right _ hY1
  have g2 : K * (c * B) ≤ K * (c * Y) := Nat.mul_le_mul_left K (Nat.mul_le_mul_left c hBY)
  omega

end OutTM

end SigabaNeo.ComponentMachines.RingParser
