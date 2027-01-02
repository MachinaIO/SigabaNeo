import PE.ExpLUT.Impl.Parse.TopRun

/-!
# The parsing machine: the longest words

With `B = R N (K + Kp)` (the ballast) and
`Bt = |X| + |L| + B + Σ |param words| + 1`, no word of `ParseTM.prog` is ever longer than
`2 Bt + 20` (`maxLe_prog`).
-/

namespace SigabaNeo.ComponentMachines.ExpLUTParse

open SigabaNeo.ComponentMachines.RingParser

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.Circuit

namespace ParseTM

theorem maxLe_seq_iff' {k M : ℕ} {p q : Prog k} {s : Store k} :
    MaxLe M (.seq p q) s ↔ MaxLe M p s ∧ MaxLe M q (run p s) := Iff.rfl

/-- The global word bound. -/
def Bt (S k Nx W nb nh Np Kp : ℕ) (X L : List Bool) : ℕ :=
  X.length + L.length + RF S k * NF S k * (KF S k + Kp) + Nat.size S + Nat.size k + Nat.size Nx +
    Nat.size W + Nat.size nb + Nat.size nh + Nat.size Np + Nat.size Kp + 1

section Lengths

variable (S k Nx W nb nh Np Kp : ℕ) (X L : List Bool)

theorem length_cl : (cl X L).length = 2 * X.length + 2 := by
  rw [cl, ← CellsTM.cw_cellsOf, List.length_append, CellsTM.length_cw]; rfl

theorem length_OA : (OA S k X L).length = RF S k * NF S k * KF S k := by
  obtain ⟨h1, h2, h3, -⟩ := shape_p1 (RF S k) (NF S k) (KF S k) (cl X L)
  rw [OA, OutTM.length_flatten_regs (K := NF S k * KF S k), List.length_map, rr, h1,
    Nat.mul_assoc]
  intro x hx
  obtain ⟨r0, hr, rfl⟩ := List.mem_map.mp hx
  rw [OutTM.length_flatten_regs _ (h3 r0 hr), h2 r0 hr]

theorem length_OB : (OB S k X L).length = RF S k * NF S k * KF S k := by
  obtain ⟨-, -, -, h4, h5⟩ := shape_p1 (RF S k) (NF S k) (KF S k) (cl X L)
  rw [OB, rr, OutTM.length_flatten_regs _ h5, h4]

theorem dimsF :
    1 ≤ NF S k ∧ 1 ≤ KF S k ∧ 1 ≤ RF S k ∧ mbF S k + KF S k ≤ RF S k ∧
      addrF S * 2 ≤ RF S k := by
  obtain ⟨hN1, -, -, -, -, -, -, -, hK1, -, -, hR, hb⟩ := dim_bounds S k
  refine ⟨hN1, hK1, ?_, ?_, ?_⟩ <;> rw [← hR] <;> omega

theorem shape_aR : (aR S k X L).length = RF S k * NF S k ∧ ∀ x ∈ aR S k X L, x.length = KF S k := by
  obtain ⟨-, hK1, -⟩ := dimsF S k
  obtain ⟨h1, h2, h3, -⟩ := shape_p1 (RF S k) (NF S k) (KF S k) (cl X L)
  have h2K : 2 ≤ 2 ^ KF S k :=
    (Nat.pow_le_pow_right (by norm_num) hK1 : 2 ^ 1 ≤ 2 ^ KF S k)
  have : NeZero (2 ^ KF S k - 1) := ⟨by omega⟩
  exact ⟨length_aOut _ _ _ h1, fun x hx => (aOut_reg _ _ _ h2 h3 x hx).1⟩

theorem shape_vR : (vR S k X L).length = RF S k * NF S k ∧ ∀ x ∈ vR S k X L, x.length = KF S k := by
  obtain ⟨-, hK1, -⟩ := dimsF S k
  obtain ⟨-, -, -, h4, h5⟩ := shape_p1 (RF S k) (NF S k) (KF S k) (cl X L)
  have h2K : 2 ≤ 2 ^ KF S k :=
    (Nat.pow_le_pow_right (by norm_num) hK1 : 2 ^ 1 ≤ 2 ^ KF S k)
  have : NeZero (2 ^ KF S k - 1) := ⟨by omega⟩
  exact ⟨length_bOut _ _ _ h4, fun x hx => (bOut_reg _ _ h5 x hx).1⟩

theorem length_aR : (aR S k X L).flatten.length = RF S k * NF S k * KF S k := by
  rw [OutTM.length_flatten_regs _ (shape_aR S k X L).2, (shape_aR S k X L).1]

theorem length_vR : (vR S k X L).flatten.length = RF S k * NF S k * KF S k := by
  rw [OutTM.length_flatten_regs _ (shape_vR S k X L).2, (shape_vR S k X L).1]

theorem length_maskW_le (Kp : ℕ) (ok : Bool) (l : List (List Bool)) :
    (OutTM.maskW Kp ok l).length ≤ l.length * Kp :=
  OutTM.length_flatMap_le Kp l _ fun x _ => by rw [Component.length_bitsBE]

theorem length_portRegs_le {mb K b N : ℕ} {a v : List (List Bool)}
    (ha : a.length = (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N)
    (hv : v.length = (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N) (p : ℕ) :
    ((portRegs mb K b N a v).getD p []).length ≤ (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N := by
  set R := mb + K + 1 + K * (2 * b) + K * (2 * b) with hR
  have hN : N ≤ R * N := Nat.le_mul_of_pos_left _ (by omega)
  have hH : 2 * b * (2 * (K * N)) ≤ R * N := by
    rw [show 2 * b * (2 * (K * N)) = (K * (2 * b) + K * (2 * b)) * N by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  match p with
  | 0 => simp only [portRegs, List.getD_cons_zero, List.length_take]; omega
  | 1 => simp only [portRegs, List.getD_cons_succ, List.getD_cons_zero, List.length_take]; omega
  | 2 =>
    simp only [portRegs, List.getD_cons_succ, List.getD_cons_zero]
    exact (OutTM.length_rowAt_le N a _).trans hN
  | 3 =>
    simp only [portRegs, List.getD_cons_succ, List.getD_cons_zero]
    exact (OutTM.length_rowAt_le N v _).trans hN
  | 4 =>
    simp only [portRegs, List.getD_cons_succ, List.getD_cons_zero]
    exact (OutTM.length_hOrder_le mb K b N a).trans hH
  | 5 =>
    simp only [portRegs, List.getD_cons_succ, List.getD_cons_zero]
    exact (OutTM.length_hOrder_le mb K b N v).trans hH
  | n + 6 => simp [portRegs]

theorem length_outs_le (p : ℕ) : (outs S k Kp X L p).length ≤ RF S k * NF S k * Kp := by
  have hR : RF S k = mbF S k + KF S k + 1 + KF S k * (2 * addrF S) + KF S k * (2 * addrF S) := by
    unfold RF; ring
  have h := length_portRegs_le (mb := mbF S k) (K := KF S k) (b := addrF S) (N := NF S k)
    (a := aR S k X L) (v := vR S k X L) ((shape_aR S k X L).1.trans (by rw [hR]))
    ((shape_vR S k X L).1.trans (by rw [hR])) p
  rw [← hR] at h
  exact (length_maskW_le _ _ _).trans (Nat.mul_le_mul_right _ h)

/-- The sizes the stores are built from, all at most the ballast `B = R N (K + Kp)`. -/
theorem le_bal :
    1 ≤ NF S k ∧ 1 ≤ KF S k ∧ 1 ≤ RF S k ∧ NF S k ≤ RF S k * NF S k * (KF S k + Kp) ∧
      KF S k ≤ RF S k * NF S k * (KF S k + Kp) ∧ RF S k ≤ RF S k * NF S k * (KF S k + Kp) ∧
      mbF S k + KF S k ≤ RF S k * NF S k * (KF S k + Kp) ∧
      addrF S * 2 ≤ RF S k * NF S k * (KF S k + Kp) ∧ Kp ≤ RF S k * NF S k * (KF S k + Kp) ∧
      RF S k * NF S k ≤ RF S k * NF S k * (KF S k + Kp) ∧
      RF S k * NF S k * KF S k + RF S k * NF S k * Kp = RF S k * NF S k * (KF S k + Kp) ∧
      1 ≤ RF S k * NF S k := by
  obtain ⟨hN1, hK1, hR1, hmk, hb⟩ := dimsF S k
  have hRN : 1 ≤ RF S k * NF S k := Nat.mul_pos hR1 hN1
  have h1 : RF S k ≤ RF S k * NF S k := Nat.le_mul_of_pos_right _ hN1
  have h2 : NF S k ≤ RF S k * NF S k := Nat.le_mul_of_pos_left _ hR1
  have h3 : RF S k * NF S k ≤ RF S k * NF S k * (KF S k + Kp) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h4 : Kp ≤ RF S k * NF S k * Kp := Nat.le_mul_of_pos_left _ hRN
  have h5 : RF S k * NF S k * KF S k + RF S k * NF S k * Kp =
      RF S k * NF S k * (KF S k + Kp) := by ring
  refine ⟨hN1, hK1, hR1, by omega, ?_, by omega, by omega, by omega, by omega, h3, h5, hRN⟩
  have : RF S k * NF S k ≤ RF S k * NF S k * KF S k := Nat.le_mul_of_pos_right _ hK1
  omega

end Lengths

/-! ### The stores of the ballast -/

section Ballast

variable (S k Nx W nb nh Np Kp : ℕ) (X L : List Bool)

/-- After the first product. -/
def lb1 : List (List Bool) :=
  l1 S k Nx W nb nh Np Kp X L ++ [[], [], [], [], [], [], [], r (RF S k * NF S k)]

/-- After the second product. -/
def lb2 : List (List Bool) :=
  l1 S k Nx W nb nh Np Kp X L ++
    [[], [], [], [], [], [], r (RF S k * NF S k * KF S k), r (RF S k * NF S k)]

/-- After the third product. -/
def lb3 : List (List Bool) :=
  l1 S k Nx W nb nh Np Kp X L ++ [[], [], [], [], [], [], bal S k Kp, r (RF S k * NF S k)]

theorem run_mul1 : run (mulU 12 10 23 30 31) (ofList (l1 S k Nx W nb nh Np Kp X L) : Store 56) =
    ofList (lb1 S k Nx W nb nh Np Kp X L) := by
  rw [run_mulU' (a := 12) (b := 10) (d := 23) (c := 30) (t := 31) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl rfl]
  funext t
  fin_cases t <;> simp [l1, lb1, P, U]

theorem run_mul2 : run (mulU 23 11 22 30 31) (ofList (lb1 S k Nx W nb nh Np Kp X L) : Store 56) =
    ofList (lb2 S k Nx W nb nh Np Kp X L) := by
  rw [run_mulU' (a := 23) (b := 11) (d := 22) (c := 30) (t := 31) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl rfl]
  funext t
  fin_cases t <;> simp [l1, lb1, lb2, P, U]

theorem run_mul3 : run (mulU 23 15 22 30 31) (ofList (lb2 S k Nx W nb nh Np Kp X L) : Store 56) =
    ofList (lb3 S k Nx W nb nh Np Kp X L) := by
  rw [run_mulU' (a := 23) (b := 15) (d := 22) (c := 30) (t := 31) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl rfl]
  funext t
  fin_cases t <;> simp [l1, lb2, lb3, P, U, bal, mul_add]

theorem run_clear23 : run (.prim (.clear 23)) (ofList (lb3 S k Nx W nb nh Np Kp X L) : Store 56) =
    ofList (l2 S k Nx W nb nh Np Kp X L) := by
  funext t
  fin_cases t <;> rfl

end Ballast

/-! ### The longest words of the stores -/

section MaxLen

variable (S k Nx W nb nh Np Kp : ℕ) (X L : List Bool)

/-- Every word of every store between the phases has at most `2 Bt` bits. -/
macro "maxlen_tac" h:term : tactic => `(tactic| (
  obtain ⟨hN1, hK1, hR1, hN, hK, hR, hmk, hb, hKp, hRN, hsum, hRN1⟩ := $h
  apply maxLen_ofList_le
  simp [l0, l1, l2, l3, l4, l5, l6, lb1, lb2, lb3, P, U, bal, Bt, length_cl, length_OA,
    length_OB, length_aR, length_vR, DimsTM.length_pw, -List.length_flatten]
  omega))

theorem maxLen_l0 : maxLen (ofList (l0 S k Nx W nb nh Np Kp X L) : Store 56) ≤
    2 * Bt S k Nx W nb nh Np Kp X L := by maxlen_tac le_bal S k Kp
theorem maxLen_l1 : maxLen (ofList (l1 S k Nx W nb nh Np Kp X L) : Store 56) ≤
    2 * Bt S k Nx W nb nh Np Kp X L := by maxlen_tac le_bal S k Kp
theorem maxLen_lb1 : maxLen (ofList (lb1 S k Nx W nb nh Np Kp X L) : Store 56) ≤
    2 * Bt S k Nx W nb nh Np Kp X L := by maxlen_tac le_bal S k Kp
theorem maxLen_lb2 : maxLen (ofList (lb2 S k Nx W nb nh Np Kp X L) : Store 56) ≤
    2 * Bt S k Nx W nb nh Np Kp X L := by maxlen_tac le_bal S k Kp
theorem maxLen_lb3 : maxLen (ofList (lb3 S k Nx W nb nh Np Kp X L) : Store 56) ≤
    2 * Bt S k Nx W nb nh Np Kp X L := by maxlen_tac le_bal S k Kp
theorem maxLen_l2 : maxLen (ofList (l2 S k Nx W nb nh Np Kp X L) : Store 56) ≤
    2 * Bt S k Nx W nb nh Np Kp X L := by maxlen_tac le_bal S k Kp
theorem maxLen_l3 : maxLen (ofList (l3 S k Nx W nb nh Np Kp X L) : Store 56) ≤
    2 * Bt S k Nx W nb nh Np Kp X L := by maxlen_tac le_bal S k Kp
theorem maxLen_l4 : maxLen (ofList (l4 S k Nx W nb nh Np Kp X L) : Store 56) ≤
    2 * Bt S k Nx W nb nh Np Kp X L := by maxlen_tac le_bal S k Kp
theorem maxLen_l5 : maxLen (ofList (l5 S k Nx W nb nh Np Kp X L) : Store 56) ≤
    2 * Bt S k Nx W nb nh Np Kp X L := by maxlen_tac le_bal S k Kp

theorem maxLen_l6 : maxLen (ofList (l6 S k Nx W nb nh Np Kp X L) : Store 56) ≤
    2 * Bt S k Nx W nb nh Np Kp X L := by
  have o0 := length_outs_le S k Kp X L 0
  have o1 := length_outs_le S k Kp X L 1
  have o2 := length_outs_le S k Kp X L 2
  have o3 := length_outs_le S k Kp X L 3
  have o4 := length_outs_le S k Kp X L 4
  have o5 := length_outs_le S k Kp X L 5
  maxlen_tac le_bal S k Kp

end MaxLen

/-! ### The bound along the run -/

section MaxLeProg

variable (S k Nx W nb nh Np Kp : ℕ) (X L : List Bool)

theorem outside_le {n : ℕ} {u : Fin n → Fin 56} {M : ℕ} {l : List (List Bool)}
    (h : maxLen (ofList l : Store 56) ≤ M) :
    ∀ t, (∀ m, u m ≠ t) → ((ofList l : Store 56) t).length ≤ M :=
  fun t _ => (length_le_maxLen _ t).trans h

theorem maxLen_small {n M : ℕ} {l : List (List Bool)} (h : ∀ x ∈ l, x.length ≤ M) :
    maxLen (ofList l : Store n) ≤ M := maxLen_ofList_le h

/-- **No word of the parsing machine is longer than `2 Bt + 20`.** -/
theorem maxLe_prog :
    MaxLe (2 * Bt S k Nx W nb nh Np Kp X L + 20) prog
      (ofList (l0 S k Nx W nb nh Np Kp X L)) := by
  obtain ⟨hN1, hK1, hR1, hN, hK, hR, hmk, hb, hKp, hRN, hsum, hRN1⟩ := le_bal S k Kp
  set M := 2 * Bt S k Nx W nb nh Np Kp X L + 20 with hM
  have hBtE : Bt S k Nx W nb nh Np Kp X L = X.length + L.length +
      RF S k * NF S k * (KF S k + Kp) + Nat.size S + Nat.size k + Nat.size Nx + Nat.size W +
      Nat.size nb + Nat.size nh + Nat.size Np + Nat.size Kp + 1 := rfl
  have e0 := maxLen_l0 S k Nx W nb nh Np Kp X L
  have e1 := maxLen_l1 S k Nx W nb nh Np Kp X L
  have eb1 := maxLen_lb1 S k Nx W nb nh Np Kp X L
  have eb2 := maxLen_lb2 S k Nx W nb nh Np Kp X L
  have eb3 := maxLen_lb3 S k Nx W nb nh Np Kp X L
  have e2 := maxLen_l2 S k Nx W nb nh Np Kp X L
  have e3 := maxLen_l3 S k Nx W nb nh Np Kp X L
  have e4 := maxLen_l4 S k Nx W nb nh Np Kp X L
  have e5 := maxLen_l5 S k Nx W nb nh Np Kp X L
  have e6 := maxLen_l6 S k Nx W nb nh Np Kp X L
  have hcl := length_cl X L
  have hOA := length_OA S k X L
  have hOB := length_OB S k X L
  have hRNK : RF S k * NF S k * KF S k ≤ RF S k * NF S k * (KF S k + Kp) := by omega
  refine maxLe_seq_iff'.2 ⟨?_, ?_⟩
  · -- the dimensions
    refine maxLe_map uD_inj M _ _ (outside_le (by omega)) ?_
    rw [comp_l0]
    refine maxLe_seq_iff'.2 ⟨maxLen_small ?_, ?_⟩
    · simp; omega
    · rw [run_copy00]
      exact DimsTM.maxLe_dimsP S k Kp (by simp; omega)
  rw [run_dimsPh]
  simp only [rest, seqs]
  refine maxLe_seq_iff'.2 ⟨?_, ?_⟩
  · -- the ballast
    simp only [ballast, seqs]
    refine maxLe_seq_iff'.2 ⟨?_, ?_⟩
    · exact maxLe_mulU (a := 12) (b := 10) (d := 23) (c := 30) (t := 31) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl (by omega)
        (by simp [l1, P, U]; omega)
    rw [run_mul1]
    refine maxLe_seq_iff'.2 ⟨?_, ?_⟩
    · exact maxLe_mulU (a := 23) (b := 11) (d := 22) (c := 30) (t := 31) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl (by omega)
        (by simp [lb1, l1, P, U]; omega)
    rw [run_mul2]
    refine maxLe_seq_iff'.2 ⟨?_, ?_⟩
    · exact maxLe_mulU (a := 23) (b := 15) (d := 22) (c := 30) (t := 31) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl (by omega)
        (by simp [lb2, l1, P, U]; omega)
    rw [run_mul3]
    show maxLen _ ≤ M
    omega
  rw [run_ballast]
  refine maxLe_seq_iff'.2 ⟨?_, ?_⟩
  · -- the cells
    refine maxLe_map uC_inj M _ _ (outside_le (by omega)) ?_
    rw [comp_l2]
    exact CellsTM.maxLe_cellsP X L (by omega)
  rw [run_cellsPh]
  refine maxLe_seq_iff'.2 ⟨?_, ?_⟩
  · -- the read pass
    refine maxLe_map u1_inj M _ _ (outside_le (by omega)) ?_
    rw [comp_l3]
    have : maxLen (ofList [cl X L, r (RF S k), r (NF S k), r (KF S k)] : Store 16) ≤
        2 * X.length + 2 + RF S k * NF S k * (KF S k + Kp) :=
      maxLen_small (by simp [hcl]; omega)
    exact maxLe_pass1 (m := RF S k) (N := NF S k) (K := KF S k) _ (by simp) (by simp) (by simp) (blank_s1 S k X L) (by omega)
  rw [run_pass1Ph]
  refine maxLe_seq_iff'.2 ⟨?_, ?_⟩
  · -- the check pass
    refine maxLe_map u2_inj M _ _ (outside_le (by omega)) ?_
    rw [comp_l4]
    have : maxLen (ofList [cl X L, r (RF S k), r (NF S k), r (KF S k), OA S k X L, OB S k X L] :
        Store 35) ≤ 2 * X.length + 2 + RF S k * NF S k * (KF S k + Kp) :=
      maxLen_small (by simp [hcl, hOA, hOB]; omega)
    exact maxLe_pass2 M _ (by omega)
  rw [run_pass2Ph]
  refine maxLe_seq_iff'.2 ⟨?_, ?_⟩
  · -- the output phase
    refine maxLe_map uO_inj M _ _ (outside_le (by omega)) ?_
    rw [comp_l5]
    have hR' : RF S k = mbF S k + KF S k + 1 + KF S k * (2 * addrF S) +
        KF S k * (2 * addrF S) := by unfold RF; ring
    refine OutTM.maxLe_blk (blkIn S k Kp X L) hN1 ?_ (by simp [sO]; omega)
    rw [← hR']; omega
  rw [run_outPh]
  exact maxLe_of_noGrow finP (by decide) _ (by omega)

end MaxLeProg

end ParseTM

end SigabaNeo.ComponentMachines.ExpLUTParse
