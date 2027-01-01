import SigabaNeoStd.Machines.ComponentMachine.Sampler.Blocks

/-!
# The templates of the sampler machines

The sampler machines run on twenty tapes. The first four hold the parameters `n`, `N`, `K`, `X` in
binary (`X` is the number of coins of one coefficient; for `SampleU` it is a copy of `K`); tape `4`
receives the output. `preBase` writes, from the parameters,

| tape | word |
| --- | --- |
| `5` | `1^(n N)`, the counter of the coefficients |
| `6` | `1^X` |
| `7` | `1^K` |
| `8` | `0 1^K`, the modulus `2^K − 1` in `K + 1` bits |
| `9` | `0^(K+1)`, the zero register |
| `10` | `1^(n N X)`, the template of the coins |
| `16` | `0^(n N K)`, the empty output register |

and leaves every other tape blank (`run_preBase`), in at most `100 (L + 1)²` steps for the bound
`L` on its word lengths (`time_preBase`).
-/

namespace SigabaNeo.ComponentMachines.Sampler

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

/-- A parameter in binary. -/
def Wb (x : ℕ) : List Bool := Circuit.Component.bitsBE (Nat.size x) x

theorem length_Wb (x : ℕ) : (Wb x).length = Nat.size x := Circuit.Component.length_bitsBE _ _

theorem bitsVal_Wb (x : ℕ) : bitsVal (Wb x) = x := bitsVal_bitsBE_size x

/-- `b^m`. -/
abbrev rp (b : Bool) (m : ℕ) : List Bool := List.replicate m b

/-! ### The program -/

def p1 : Prog 20 := unaryB 2 13 14 7 15
def p2 : Prog 20 := unaryB 3 13 14 6 15
def p3 : Prog 20 := unaryB 1 13 14 18 15
def p4 : Prog 20 := unaryB 0 13 14 17 15
def p5 : Prog 20 := rep 17 18 13 5 true
def p6 : Prog 20 := .seq (.prim (.clear 18)) (.seq (.prim (.copy 18 5)) (rep 18 6 13 10 true))
def p7 : Prog 20 := .seq (.prim (.copy 18 5)) (rep 18 7 13 16 false)
def p8 : Prog 20 := .seq (.prim (.copy 8 7)) (.seq (.prim (.cons 8 false))
  (.seq (.prim (.copy 9 8)) (setZero 9)))

def preBase : Prog 20 := .seq p1 (.seq p2 (.seq p3 (.seq p4 (.seq p5 (.seq p6 (.seq p7 p8))))))

theorem wf_preBase : preBase.WF := by
  simp [preBase, p1, p2, p3, p4, p5, p6, p7, p8, unaryB, unaryBody, rep, fill, setZero, Prog.WF,
    Prog.Preserves, Prim.writes]

theorem coinFree_preBase : preBase.CoinFree := rfl

/-! ### Stores -/

variable (n N K X : ℕ)

def T0 : Store 20 := ofList [Wb n, Wb N, Wb K, Wb X]
def T1 : Store 20 := ofList [Wb n, Wb N, Wb K, Wb X, [], [], [], rp true K]
def T2 : Store 20 := ofList [Wb n, Wb N, Wb K, Wb X, [], [], rp true X, rp true K]
def T3 : Store 20 := ofList [Wb n, Wb N, Wb K, Wb X, [], [], rp true X, rp true K,
  [], [], [], [], [], [], [], [], [], [], rp true N]
def T4 : Store 20 := ofList [Wb n, Wb N, Wb K, Wb X, [], [], rp true X, rp true K,
  [], [], [], [], [], [], [], [], [], rp true n, rp true N]
def T5 : Store 20 := ofList [Wb n, Wb N, Wb K, Wb X, [], rp true (n * N), rp true X, rp true K,
  [], [], [], [], [], [], [], [], [], [], rp true N]
def T6 : Store 20 := ofList [Wb n, Wb N, Wb K, Wb X, [], rp true (n * N), rp true X, rp true K,
  [], [], rp true (n * N * X)]
def T7 : Store 20 := ofList [Wb n, Wb N, Wb K, Wb X, [], rp true (n * N), rp true X, rp true K,
  [], [], rp true (n * N * X), [], [], [], [], [], rp false (n * N * K)]
/-- The store after `preBase`. -/
def Sp : Store 20 := ofList [Wb n, Wb N, Wb K, Wb X, [], rp true (n * N), rp true X, rp true K,
  false :: rp true K, rp false (K + 1), rp true (n * N * X), [], [], [], [], [],
  rp false (n * N * K)]

/-! ### Runs -/

theorem run1 : run p1 (T0 n N K X) = T1 n N K X := by
  rw [p1, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext i; fin_cases i <;> simp [T0, T1, bitsVal_Wb]

theorem run2 : run p2 (T1 n N K X) = T2 n N K X := by
  rw [p2, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext i; fin_cases i <;> simp [T1, T2, bitsVal_Wb]

theorem run3 : run p3 (T2 n N K X) = T3 n N K X := by
  rw [p3, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext i; fin_cases i <;> simp [T2, T3, bitsVal_Wb]

theorem run4 : run p4 (T3 n N K X) = T4 n N K X := by
  rw [p4, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext i; fin_cases i <;> simp [T3, T4, bitsVal_Wb]

theorem run5 : run p5 (T4 n N K X) = T5 n N K X := by
  rw [p5, run_rep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ _ rfl]
  funext i; fin_cases i <;> simp [T4, T5]

/-- The store inside `p6`, before the repetition. -/
def T5' : Store 20 := ofList [Wb n, Wb N, Wb K, Wb X, [], rp true (n * N), rp true X, rp true K,
  [], [], [], [], [], [], [], [], [], [], rp true (n * N)]

theorem run6a : run (.seq (.prim (.clear 18)) (.prim (.copy 18 5))) (T5 n N K X) = T5' n N K X := by
  funext i; fin_cases i <;> simp [T5, T5']

theorem run6 : run p6 (T5 n N K X) = T6 n N K X := by
  have e : run p6 (T5 n N K X) = run (rep 18 6 13 10 true) (T5' n N K X) := by
    rw [← run6a]; rfl
  rw [e, run_rep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ _ rfl]
  funext i; fin_cases i <;> simp [T5', T6]

def T6' : Store 20 := ofList [Wb n, Wb N, Wb K, Wb X, [], rp true (n * N), rp true X, rp true K,
  [], [], rp true (n * N * X), [], [], [], [], [], [], [], rp true (n * N)]

theorem run7 : run p7 (T6 n N K X) = T7 n N K X := by
  have e : run p7 (T6 n N K X) = run (rep 18 7 13 16 false) (T6' n N K X) := by
    rw [p7, run_seq]; congr 1; funext i; fin_cases i <;> simp [T6, T6']
  rw [e, run_rep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ _ rfl]
  funext i; fin_cases i <;> simp [T6', T7]

theorem run8 : run p8 (T7 n N K X) = Sp n N K X := by
  funext i; fin_cases i <;> simp [p8, T7, Sp, setZero, run_prim, Prim.apply, carryOp_zeroOp_snd,
    List.replicate_succ]

/-- **The templates.** -/
theorem run_preBase : run preBase (T0 n N K X) = Sp n N K X := by
  simp only [preBase, run_seq, run1, run2, run3, run4, run5, run6, run7, run8]

/-! ### Running time -/

/-- A bound on every word along the run. -/
def Lp : ℕ := Nat.size n + Nat.size N + Nat.size K + Nat.size X + n + N + K + X + n * N +
  n * N * X + n * N * K + 1

macro "lp_tac" : tactic => `(tactic| (rw [maxLen_le_iff]; intro i; fin_cases i <;>
  simp [T0, T1, T2, T3, T4, T5, T5', T6, T6', T7, Sp, length_Wb, Lp] <;> omega))

theorem m0 : maxLen (T0 n N K X) ≤ Lp n N K X := by lp_tac
theorem m1 : maxLen (T1 n N K X) ≤ Lp n N K X := by lp_tac
theorem m2 : maxLen (T2 n N K X) ≤ Lp n N K X := by lp_tac
theorem m3 : maxLen (T3 n N K X) ≤ Lp n N K X := by lp_tac
theorem m4 : maxLen (T4 n N K X) ≤ Lp n N K X := by lp_tac
theorem m5 : maxLen (T5 n N K X) ≤ Lp n N K X := by lp_tac
theorem m5' : maxLen (T5' n N K X) ≤ Lp n N K X := by lp_tac
theorem m6 : maxLen (T6 n N K X) ≤ Lp n N K X := by lp_tac
theorem m6' : maxLen (T6' n N K X) ≤ Lp n N K X := by lp_tac
theorem m7 : maxLen (T7 n N K X) ≤ Lp n N K X := by lp_tac
theorem mp : maxLen (Sp n N K X) ≤ Lp n N K X := by lp_tac

section Time

variable {n N K X}

theorem cnt_unary_le {src rem cnt' dst tmp : Fin 20} (h1 : src ≠ rem) (h2 : src ≠ cnt')
    (h3 : src ≠ dst) (h4 : src ≠ tmp) (h5 : rem ≠ cnt') (h6 : rem ≠ dst) (h7 : rem ≠ tmp)
    (h8 : cnt' ≠ dst) (h9 : cnt' ≠ tmp) (h10 : dst ≠ tmp) (s : Store 20) (hrem : s rem = [])
    (hcnt : s cnt' = []) (hdst : s dst = []) (htmp : s tmp = []) {L : ℕ} (hs : maxLen s ≤ L)
    (hv : bitsVal (s src) ≤ L) :
    MaxLe L (unaryB src rem cnt' dst tmp) s ∧
      cnt L (unaryB src rem cnt' dst tmp) s ≤ 40 * (L + 1) * (L + 1) := by
  refine ⟨maxLe_unaryB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s hrem hcnt hdst htmp hs hv, ?_⟩
  have := cnt_unaryB_le h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s hrem hcnt hdst htmp L
  have hl := (length_le_maxLen s src).trans hs
  have : 20 * ((s src).length + bitsVal (s src) + 1) * (L + 1) ≤ 20 * (2 * L + 1) * (L + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  nlinarith

theorem cnt_rep_le {A B C D : Fin 20} (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C)
    (hBD : B ≠ D) (hCD : C ≠ D) (b : Bool) (s : Store 20) (hC : s C = []) {L : ℕ}
    (hs : maxLen s ≤ L) (hD : (s D).length + (s A).length * (s B).length ≤ L) :
    MaxLe L (rep A B C D b) s ∧ cnt L (rep A B C D b) s ≤ 20 * (L + 1) * (L + 1) := by
  refine ⟨maxLe_rep hAB hAC hAD hBC hBD hCD b s hC hs hD, ?_⟩
  rw [cnt_rep hAB hAC hAD hBC hBD hCD b L s hC]
  have hA := (length_le_maxLen s A).trans hs
  have hb := ite_nil_le (s B) (4 * L + 9)
  have ha := ite_nil_le (s A) (2 * L + 4 + (2 * L + 3 + (1 + if s B = [] then 1 else
    (s B).length * (4 * L + 9))))
  generalize (if s B = [] then 1 else (s B).length * (4 * L + 9)) = I at hb ha
  have h1 : (s A).length * (2 * L + 4 + (2 * L + 3 + (1 + I))) ≤
      (s A).length * (4 * L + 9) + (s A).length * (s B).length * (4 * L + 9) := by
    have := Nat.mul_le_mul_left (s A).length hb
    nlinarith
  have h2 : (s A).length * (s B).length * (4 * L + 9) ≤ L * (4 * L + 9) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : (s A).length * (4 * L + 9) ≤ L * (4 * L + 9) := Nat.mul_le_mul_right _ hA
  nlinarith

theorem maxLe_cnt_seq {L : ℕ} {p q : Prog 20} {s : Store 20} {a b : ℕ}
    (hp : MaxLe L p s ∧ cnt L p s ≤ a) (hq : MaxLe L q (run p s) ∧ cnt L q (run p s) ≤ b) :
    MaxLe L (.seq p q) s ∧ cnt L (.seq p q) s ≤ a + b :=
  ⟨⟨hp.1, hq.1⟩, by show cnt L p s + cnt L q (run p s) ≤ a + b; omega⟩

theorem maxLe_cnt_prim {L : ℕ} (p : Prim 20) {s : Store 20} (hs : maxLen s ≤ L) :
    MaxLe L (.prim p) s ∧ cnt L (.prim p) s ≤ 2 * L + 5 := by
  refine ⟨hs, ?_⟩
  have : p.pad ≤ 1 := by cases p <;> simp [Prim.pad]
  simp only [cnt]; omega

/-- **The time of `preBase`.** -/
theorem time_preBase :
    exactTime preBase (T0 n N K X) ≤ 300 * (Lp n N K X + 1) * (Lp n N K X + 1) := by
  set L := Lp n N K X with hL
  have hv0 : n ≤ L := by simp only [hL, Lp]; omega
  have hv1 : N ≤ L := by simp only [hL, Lp]; omega
  have hv2 : K ≤ L := by simp only [hL, Lp]; omega
  have hv3 : X ≤ L := by simp only [hL, Lp]; omega
  have a1 : MaxLe L p1 (T0 n N K X) ∧ cnt L p1 (T0 n N K X) ≤ _ := cnt_unary_le (src := 2) (rem := 13) (cnt' := 14) (dst := 7) (tmp := 15) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (T0 n N K X) rfl rfl rfl rfl (m0 n N K X) (by simp [T0, bitsVal_Wb]; omega)
  have a2 : MaxLe L p2 (T1 n N K X) ∧ cnt L p2 (T1 n N K X) ≤ _ := cnt_unary_le (src := 3) (rem := 13) (cnt' := 14) (dst := 6) (tmp := 15) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (T1 n N K X) rfl rfl rfl rfl (m1 n N K X) (by simp [T1, bitsVal_Wb]; omega)
  have a3 : MaxLe L p3 (T2 n N K X) ∧ cnt L p3 (T2 n N K X) ≤ _ := cnt_unary_le (src := 1) (rem := 13) (cnt' := 14) (dst := 18) (tmp := 15) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (T2 n N K X) rfl rfl rfl rfl (m2 n N K X) (by simp [T2, bitsVal_Wb]; omega)
  have a4 : MaxLe L p4 (T3 n N K X) ∧ cnt L p4 (T3 n N K X) ≤ _ := cnt_unary_le (src := 0) (rem := 13) (cnt' := 14) (dst := 17) (tmp := 15) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (T3 n N K X) rfl rfl rfl rfl (m3 n N K X) (by simp [T3, bitsVal_Wb]; omega)
  have a5 : MaxLe L p5 (T4 n N K X) ∧ cnt L p5 (T4 n N K X) ≤ _ := cnt_rep_le (A := 17) (B := 18) (C := 13) (D := 5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) true (T4 n N K X) rfl (m4 n N K X)
    (by simp [T4, hL, Lp]; omega)
  have a6 := cnt_rep_le (A := 18) (B := 6) (C := 13) (D := 10) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) true (T5' n N K X) rfl (m5' n N K X)
    (by simp [T5', hL, Lp]; omega)
  have a7 := cnt_rep_le (A := 18) (B := 7) (C := 13) (D := 16) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) false (T6' n N K X) rfl (m6' n N K X)
    (by simp [T6', hL, Lp]; omega)
  have b6 : MaxLe L p6 (T5 n N K X) ∧ cnt L p6 (T5 n N K X) ≤ _ := maxLe_cnt_seq (maxLe_cnt_prim (.clear 18) (m5 n N K X))
    (maxLe_cnt_seq (maxLe_cnt_prim (.copy 18 5) (by
      rw [run_clear]; exact maxLen_update_le _ _ _ (m5 n N K X) (by simp))) (by rw [← run6a, run_seq] at a6; exact a6))
  have e7 : run (.prim (.copy 18 5)) (T6 n N K X) = T6' n N K X := by
    funext i; fin_cases i <;> simp [T6, T6']
  have b7 : MaxLe L p7 (T6 n N K X) ∧ cnt L p7 (T6 n N K X) ≤ _ := maxLe_cnt_seq (maxLe_cnt_prim (.copy 18 5) (m6 n N K X)) (by rw [e7]; exact a7)
  have hT7a : maxLen (run (.prim (.copy 8 7)) (T7 n N K X)) ≤ L := by
    rw [run_copy]; exact maxLen_update_le _ _ _ (m7 n N K X) (by simp [T7]; omega)
  have hT7b : maxLen (run (.prim (.cons 8 false)) (run (.prim (.copy 8 7)) (T7 n N K X))) ≤ L := by
    simp only [run_copy, run_prim, Prim.apply]
    refine maxLen_update_le _ _ _ (maxLen_update_le _ _ _ (m7 n N K X) (by simp [T7]; omega))
      (by simp [T7, hL, Lp]; omega)
  have hT7c : maxLen (run (.prim (.copy 9 8)) (run (.prim (.cons 8 false))
      (run (.prim (.copy 8 7)) (T7 n N K X)))) ≤ L := by
    rw [run_copy]; exact maxLen_update_le _ _ _ hT7b ((length_le_maxLen _ _).trans hT7b)
  have b8 : MaxLe L p8 (T7 n N K X) ∧ cnt L p8 (T7 n N K X) ≤ _ := maxLe_cnt_seq (maxLe_cnt_prim (.copy 8 7) (m7 n N K X))
    (maxLe_cnt_seq (maxLe_cnt_prim (.cons 8 false) hT7a)
      (maxLe_cnt_seq (maxLe_cnt_prim (.copy 9 8) hT7b) (maxLe_cnt_prim (.carry zeroOp 9 9) hT7c)))
  have c7 := maxLe_cnt_seq b7 (by rw [run7]; exact b8)
  have c6 := maxLe_cnt_seq b6 (by rw [run6]; exact c7)
  have c5 := maxLe_cnt_seq a5 (by rw [run5]; exact c6)
  have c4 := maxLe_cnt_seq a4 (by rw [run4]; exact c5)
  have c3 := maxLe_cnt_seq a3 (by rw [run3]; exact c4)
  have c2 := maxLe_cnt_seq a2 (by rw [run2]; exact c3)
  have h := maxLe_cnt_seq a1 (by rw [run1]; exact c2)
  have h2 := h.2
  simp only [← hL] at h2
  refine (exactTime_le_cnt _ _ h.1).trans (h2.trans ?_)
  nlinarith

end Time

end SigabaNeo.ComponentMachines.Sampler
