import PE.ExpLUT.Impl.Parse.TopMax

/-!
# The parsing machine: the running time

With `Lt = |X| + 1 + R N² K + oe₁` (the sweeps of the cell phase, of the passes and of the output
phase) and `Bt` the global word bound of `TopMax`, the exact running time of `ParseTM.prog` is
`Θ(Lt · Bt)` (`time_bounds`):

* from above, every word is at most `2 Bt + 20` long (`maxLe_prog`), so the time is at most the
  charged time at that bound, which the blocks bound by `C (M + 1) Lt`;
* from below, the parameter tapes, the input tapes and the ballast are untouched by the cell phase,
  the read pass and the output phase, so their total length `Bt - 1` bounds every store of these
  phases from below, tape by tape.
-/

namespace SigabaNeo.ComponentMachines.ExpLUTParse

open SigabaNeo.ComponentMachines.RingParser

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.Circuit

namespace ParseTM

/-- The sweep count. -/
def Lt (S k Kp : ℕ) (X : List Bool) : ℕ :=
  X.length + 1 + RF S k * NF S k * NF S k * KF S k +
    OutTM.oe₁ (mbF S k) (KF S k) (addrF S) (NF S k) Kp

/-! ### Generic facts -/

theorem maxGe_zero {k : ℕ} : ∀ (p : Prog k) (s : Store k), MaxGe 0 p s
  | .prim _, _ => Nat.zero_le _
  | .coin _, _ => Nat.zero_le _
  | .seq p q, s => ⟨maxGe_zero p s, maxGe_zero q _⟩
  | .ifBlank i p q, s => by
    simp only [MaxGe]; split_ifs
    · exact maxGe_zero p s
    · exact maxGe_zero q s
  | .ifBit i p q, s => by
    simp only [MaxGe]; split_ifs
    · exact maxGe_zero p s
    · exact maxGe_zero q s
  | .loop _ body, _ => fun _ _ => ⟨Nat.zero_le _, maxGe_zero body _⟩

/-- Each untouched tape bounds the time of a phase whose charged time is at least `Lph · M`. -/
theorem lower_sum {k : ℕ} (p : Prog k) (hp : p.CoinFree) (s : Store k) (Lph : ℕ)
    (hL : ∀ M, Lph * M ≤ cnt M p s) :
    ∀ cs : List (Fin k), (∀ c ∈ cs, p.Preserves c) →
      Lph * (cs.map fun c => (s c).length).sum ≤ cs.length * exactTime p s
  | [], _ => by simp
  | c :: cs, h => by
    have h1 := (hL _).trans (cnt_le_exactTime p s (maxGe_of_preserves p hp (h c (by simp)) s))
    have h2 := lower_sum p hp s Lph hL cs fun c hc => h c (by simp [hc])
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.mul_add, Nat.succ_mul]
    omega

theorem cnt_seq' {k M : ℕ} (p q : Prog k) (s : Store k) :
    cnt M (.seq p q) s = cnt M p s + cnt M q (run p s) := rfl

theorem cnt_clears (M i : ℕ) : ∀ (n : ℕ) (s : Store 56), cnt M (clears i n) s = (n + 1) * (2 * M + 3)
  | 0, s => by simp [clears, cnt, Prim.pad]
  | n + 1, s => by
    rw [clears, cnt_seq', cnt_clears M i n]; simp only [cnt, Prim.pad]; ring

theorem cnt_moves (M : ℕ) : ∀ (n : ℕ) (s : Store 56), cnt M (moves n) s = (n + 1) * (2 * M + 3)
  | 0, s => by simp [moves, cnt, Prim.pad]
  | n + 1, s => by
    rw [moves, cnt_seq', cnt_moves M n]; simp only [cnt, Prim.pad]; ring

theorem cnt_finP (M : ℕ) (s : Store 56) : cnt M finP s = 39 * (2 * M + 3) := by
  simp only [finP, seqs, cnt_seq', cnt_clears, cnt_moves]; ring

theorem aux_le {c Q a Lt k : ℕ} (h : a ≤ k * Lt) : c * (Q * a) ≤ (c * k) * (Q * Lt) :=
  calc c * (Q * a) ≤ c * (Q * (k * Lt)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ = (c * k) * (Q * Lt) := by ring

theorem aux_le' {c Q a Lt k : ℕ} (h : a ≤ k * Lt) : c * Q * a ≤ (c * k) * (Q * Lt) := by
  rw [Nat.mul_assoc]; exact aux_le h

/-- The tapes that the cell phase, the passes and the output phase leave alone. -/
def csT : List (Fin 56) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 22]

section Time

variable (S k Nx W nb nh Np Kp : ℕ) (X L : List Bool)

theorem oe_ge : RF S k * NF S k * (KF S k + Kp) ≤
    OutTM.oe₁ (mbF S k) (KF S k) (addrF S) (NF S k) Kp := by
  have h := OutTM.oe₁_ge (mbF S k) (KF S k) (addrF S) (NF S k) Kp
  have hR : RF S k = mbF S k + KF S k + 1 + KF S k * (2 * addrF S) + KF S k * (2 * addrF S) := by
    unfold RF; ring
  rwa [← hR] at h

/-- **The charged time of the parsing machine**, from above. -/
theorem cnt_prog_le (M : ℕ) :
    cnt M prog (ofList (l0 S k Nx W nb nh Np Kp X L)) ≤ 113000 * ((M + 1) * Lt S k Kp X) := by
  obtain ⟨hN1, hK1, hR1, hN, hK, hR, hmk, hb, hKp, hRN, hsum, hRN1⟩ := le_bal S k Kp
  have hO := oe_ge S k Kp
  have hLt : Lt S k Kp X = X.length + 1 + RF S k * NF S k * NF S k * KF S k +
      OutTM.oe₁ (mbF S k) (KF S k) (addrF S) (NF S k) Kp := rfl
  have hRN_P : RF S k * NF S k ≤ RF S k * NF S k * NF S k * KF S k := by
    have := Nat.le_mul_of_pos_right (RF S k * NF S k) hN1
    have := Nat.le_mul_of_pos_right (RF S k * NF S k * NF S k) hK1
    omega
  have hR_P : RF S k ≤ RF S k * NF S k := Nat.le_mul_of_pos_right _ hN1
  have hRNK_P : RF S k * NF S k * KF S k ≤ RF S k * NF S k * NF S k * KF S k := by
    rw [Nat.mul_right_comm (RF S k * NF S k) (NF S k)]
    exact Nat.le_mul_of_pos_right _ hN1
  simp only [prog, rest, seqs, cnt_seq']
  rw [run_dimsPh, run_ballast, run_cellsPh, run_pass1Ph, run_pass2Ph, run_outPh, cnt_finP]
  -- the dimensions
  have hD : cnt M dimsPh (ofList (l0 S k Nx W nb nh Np Kp X L)) ≤
      2 * M + 3 + 30000 * ((M + 1) * (RF S k + Kp + 1)) := by
    rw [dimsPh, cnt_map uD_inj, comp_l0, cnt_seq', run_copy00]
    have := DimsTM.cnt_dimsP S k Kp M
    simp only [cnt, Prim.pad] at this ⊢
    omega
  have hD' := aux_le (c := 30000) (Q := M + 1) (k := 3)
    (show RF S k + Kp + 1 ≤ 3 * Lt S k Kp X by omega)
  -- the ballast
  have hB : cnt M ballast (ofList (l1 S k Nx W nb nh Np Kp X L)) ≤
      9 * (M + 1) * (RF S k * NF S k + RF S k + 1) +
      9 * (M + 1) * (RF S k * NF S k * KF S k + RF S k * NF S k + 1) +
      9 * (M + 1) * (RF S k * NF S k * Kp + RF S k * NF S k + 1) + (2 * M + 3) := by
    simp only [ballast, seqs, cnt_seq']
    rw [run_mul1, run_mul2, run_mul3]
    have h1 := cnt_mulU_le (k := 56) (a := 12) (b := 10) (d := 23) (c := 30) (t := 31) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ofList (l1 S k Nx W nb nh Np Kp X L)) rfl M
    have h2 := cnt_mulU_le (k := 56) (a := 23) (b := 11) (d := 22) (c := 30) (t := 31) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ofList (lb1 S k Nx W nb nh Np Kp X L)) rfl M
    have h3 := cnt_mulU_le (k := 56) (a := 23) (b := 15) (d := 22) (c := 30) (t := 31) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ofList (lb2 S k Nx W nb nh Np Kp X L)) rfl M
    have a1 : ((ofList (l1 S k Nx W nb nh Np Kp X L) : Store 56) 12).length = RF S k := by
      simp [l1, P, U]
    have a2 : ((ofList (l1 S k Nx W nb nh Np Kp X L) : Store 56) 10).length = NF S k := by
      simp [l1, P, U]
    have a3 : ((ofList (lb1 S k Nx W nb nh Np Kp X L) : Store 56) 23).length =
        RF S k * NF S k := by simp [lb1, l1, P, U]
    have a4 : ((ofList (lb1 S k Nx W nb nh Np Kp X L) : Store 56) 11).length = KF S k := by
      simp [lb1, l1, P, U]
    have a5 : ((ofList (lb2 S k Nx W nb nh Np Kp X L) : Store 56) 23).length =
        RF S k * NF S k := by simp [lb2, l1, P, U]
    have a6 : ((ofList (lb2 S k Nx W nb nh Np Kp X L) : Store 56) 15).length = Kp := by
      simp [lb2, l1, P, U]
    rw [a1, a2] at h1
    rw [a3, a4] at h2
    rw [a5, a6] at h3
    simp only [cnt, Prim.pad]
    omega
  have hB1 := aux_le' (c := 9) (Q := M + 1) (k := 3)
    (show RF S k * NF S k + RF S k + 1 ≤ 3 * Lt S k Kp X by omega)
  have hB2 := aux_le' (c := 9) (Q := M + 1) (k := 3)
    (show RF S k * NF S k * KF S k + RF S k * NF S k + 1 ≤ 3 * Lt S k Kp X by omega)
  have hB3 := aux_le' (c := 9) (Q := M + 1) (k := 3)
    (show RF S k * NF S k * Kp + RF S k * NF S k + 1 ≤ 3 * Lt S k Kp X by omega)
  -- the cells
  have hC : cnt M (map uC CellsTM.cellsP) (ofList (l2 S k Nx W nb nh Np Kp X L)) ≤
      42 * (X.length + 1) * (M + 1) := by
    rw [cnt_map uC_inj, comp_l2]; exact (CellsTM.cnt_cellsP_bounds X L M).2
  -- the passes
  have h1 : cnt M (map u1 pass1) (ofList (l3 S k Nx W nb nh Np Kp X L)) ≤
      1000 * (RF S k * NF S k * NF S k * KF S k + 1) * (M + 1) := by
    rw [cnt_map u1_inj, comp_l3]
    exact cnt_pass1_le M _ (by simp) (by simp) (by simp) (blank_s1 S k X L) hN1 hK1
  have h2 : cnt M (map u2 pass2) (ofList (l4 S k Nx W nb nh Np Kp X L)) ≤
      10000 * (RF S k * NF S k * NF S k * KF S k + 1) * (M + 1) := by
    rw [cnt_map u2_inj, comp_l4]
    exact cnt_pass2_le M _ (RF S k) (NF S k) (KF S k) (by simp) (by simp) (by simp) hN1 hK1
  -- the output phase
  have hOut : cnt M (map uO OutTM.blk) (ofList (l5 S k Nx W nb nh Np Kp X L)) ≤
      15 * (OutTM.oe₁ (mbF S k) (KF S k) (addrF S) (NF S k) Kp + 1) * (M + 1) := by
    rw [cnt_map uO_inj, comp_l5]; exact (OutTM.cnt_blk M (blkIn S k Kp X L)).2
  have hC' : 42 * (X.length + 1) * (M + 1) ≤ 42 * ((M + 1) * Lt S k Kp X) := by
    rw [Nat.mul_assoc, Nat.mul_comm (X.length + 1)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h1' : 1000 * (RF S k * NF S k * NF S k * KF S k + 1) * (M + 1) ≤
      2000 * ((M + 1) * Lt S k Kp X) := by
    rw [Nat.mul_assoc, Nat.mul_comm _ (M + 1)]
    exact aux_le (show RF S k * NF S k * NF S k * KF S k + 1 ≤ 2 * Lt S k Kp X by omega)
  have h2' : 10000 * (RF S k * NF S k * NF S k * KF S k + 1) * (M + 1) ≤
      20000 * ((M + 1) * Lt S k Kp X) := by
    rw [Nat.mul_assoc, Nat.mul_comm _ (M + 1)]
    exact aux_le (show RF S k * NF S k * NF S k * KF S k + 1 ≤ 2 * Lt S k Kp X by omega)
  have hOut' : 15 * (OutTM.oe₁ (mbF S k) (KF S k) (addrF S) (NF S k) Kp + 1) * (M + 1) ≤
      30 * ((M + 1) * Lt S k Kp X) := by
    rw [Nat.mul_assoc, Nat.mul_comm _ (M + 1)]
    exact aux_le (show OutTM.oe₁ (mbF S k) (KF S k) (addrF S) (NF S k) Kp + 1 ≤
      2 * Lt S k Kp X by omega)
  have hQ : M + 1 ≤ (M + 1) * Lt S k Kp X := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- **The exact time of the parsing machine**, from below. -/
theorem exactTime_prog_ge :
    Lt S k Kp X * Bt S k Nx W nb nh Np Kp X L ≤
      12 * exactTime prog (ofList (l0 S k Nx W nb nh Np Kp X L)) := by
  obtain ⟨hN1, hK1, hR1, hN, hK, hR, hmk, hb, hKp, hRN, hsum, hRN1⟩ := le_bal S k Kp
  have hB1 : 1 ≤ RF S k * NF S k * (KF S k + Kp) := by omega
  set Bv := RF S k * NF S k * (KF S k + Kp) with hBv
  -- the untouched tapes
  have sum_eq : ∀ l : List (List Bool), (∀ c ∈ csT, (ofList l : Store 56) c =
      (ofList (l2 S k Nx W nb nh Np Kp X L) : Store 56) c) →
      (csT.map fun c => ((ofList l : Store 56) c).length).sum + 1 =
        Bt S k Nx W nb nh Np Kp X L ∧ ((ofList l : Store 56) 22).length = Bv := by
    intro l hl
    rw [List.map_congr_left fun c hc => by rw [hl c hc], hl 22 (by simp [csT])]
    simp [csT, l2, l1, P, U, bal, Bt]
    omega
  -- one phase
  have phase : ∀ (p : Prog 56) (l : List (List Bool)) (Lph : ℕ), p.CoinFree →
      (∀ c ∈ csT, p.Preserves c) → (∀ c ∈ csT, (ofList l : Store 56) c =
        (ofList (l2 S k Nx W nb nh Np Kp X L) : Store 56) c) →
      (∀ M, Lph * M ≤ cnt M p (ofList l)) →
      Lph * Bt S k Nx W nb nh Np Kp X L ≤ 12 * exactTime p (ofList l) := by
    intro p l Lph hp hpres hl hL
    obtain ⟨e1, e2⟩ := sum_eq l hl
    have h1 := lower_sum p hp (ofList l) Lph hL csT hpres
    have h2 := lower_sum p hp (ofList l) Lph hL [22] fun c hc => hpres c (by simp_all [csT])
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil, e2, Nat.add_zero, Nat.zero_add, Nat.one_mul] at h2
    have h3 : Lph ≤ Lph * Bv := Nat.le_mul_of_pos_right _ hB1
    rw [← e1, Nat.mul_add, Nat.mul_one]
    rw [show csT.length = 11 from rfl] at h1
    omega
  -- the cell phase, the read pass and the output phase
  have hC := phase (map uC CellsTM.cellsP) (l2 S k Nx W nb nh Np Kp X L) (X.length + 1)
    (coinFree_map _ CellsTM.coinFree_cellsP)
    (fun c hc => preserves_of_preservesB (by revert c; decide)) (fun _ _ => rfl)
    (fun M => by rw [cnt_map uC_inj, comp_l2]; exact (CellsTM.cnt_cellsP_bounds X L M).1)
  have h1 := phase (map u1 pass1) (l3 S k Nx W nb nh Np Kp X L)
    (RF S k * NF S k * NF S k * KF S k) (coinFree_map _ coinFree_pass1)
    (fun c hc => preserves_map_of_not_mem (by revert c; decide) _) (fun c hc => by
      simp only [csT, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun M => by
      rw [cnt_map u1_inj, comp_l3]
      exact cnt_pass1_ge M _ (by simp) (by simp) (by simp) (blank_s1 S k X L) hN1)
  have hO := phase (map uO OutTM.blk) (l5 S k Nx W nb nh Np Kp X L)
    (OutTM.oe₁ (mbF S k) (KF S k) (addrF S) (NF S k) Kp) (coinFree_map _ OutTM.coinFree_blk)
    (fun c hc => preserves_map_of_not_mem (by revert c; decide) _) (fun c hc => by
      simp only [csT, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun M => by rw [cnt_map uO_inj, comp_l5]; exact (OutTM.cnt_blk M (blkIn S k Kp X L)).1)
  have hsplit : exactTime (map uC CellsTM.cellsP) (ofList (l2 S k Nx W nb nh Np Kp X L)) +
      exactTime (map u1 pass1) (ofList (l3 S k Nx W nb nh Np Kp X L)) +
      exactTime (map uO OutTM.blk) (ofList (l5 S k Nx W nb nh Np Kp X L)) ≤
      exactTime prog (ofList (l0 S k Nx W nb nh Np Kp X L)) := by
    simp only [prog, rest, seqs, exactTime_seq]
    rw [run_dimsPh, run_ballast, run_cellsPh, run_pass1Ph, run_pass2Ph]
    omega
  have hLt : Lt S k Kp X = (X.length + 1) + RF S k * NF S k * NF S k * KF S k +
      OutTM.oe₁ (mbF S k) (KF S k) (addrF S) (NF S k) Kp := rfl
  rw [hLt, Nat.add_mul, Nat.add_mul]
  omega

theorem time_bounds' :
    exactTime prog (ofList (l0 S k Nx W nb nh Np Kp X L)) ≤
        2600000 * (Lt S k Kp X * Bt S k Nx W nb nh Np Kp X L) ∧
      Lt S k Kp X * Bt S k Nx W nb nh Np Kp X L ≤
        2600000 * exactTime prog (ofList (l0 S k Nx W nb nh Np Kp X L)) := by
  have hB1 : 1 ≤ Bt S k Nx W nb nh Np Kp X L := by unfold Bt; omega
  refine ⟨?_, (exactTime_prog_ge S k Nx W nb nh Np Kp X L).trans (by omega)⟩
  calc exactTime prog (ofList (l0 S k Nx W nb nh Np Kp X L))
      ≤ cnt (2 * Bt S k Nx W nb nh Np Kp X L + 20) prog (ofList (l0 S k Nx W nb nh Np Kp X L)) :=
        exactTime_le_cnt _ _ (maxLe_prog S k Nx W nb nh Np Kp X L)
    _ ≤ 113000 * ((2 * Bt S k Nx W nb nh Np Kp X L + 20 + 1) * Lt S k Kp X) :=
        cnt_prog_le S k Nx W nb nh Np Kp X L _
    _ ≤ 113000 * ((23 * Bt S k Nx W nb nh Np Kp X L) * Lt S k Kp X) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = 2599000 * (Lt S k Kp X * Bt S k Nx W nb nh Np Kp X L) := by ring
    _ ≤ 2600000 * (Lt S k Kp X * Bt S k Nx W nb nh Np Kp X L) := Nat.mul_le_mul_right _ (by norm_num)

end Time

/-- **The running time of the parsing machine** is `Θ(Lt · Bt)`, with
`Lt = |X| + 1 + R N² K + oe₁ mb K b N Kp` and
`Bt = |X| + |L| + R N (K + Kp) + Σ |param words| + 1`. -/
theorem time_bounds (S k Nx W nb nh Np Kp : ℕ) (X L : List Bool) :
    exactTime prog (ofList [Component.bitsBE (Nat.size S) S, Component.bitsBE (Nat.size k) k,
        Component.bitsBE (Nat.size Nx) Nx, Component.bitsBE (Nat.size W) W, Component.bitsBE (Nat.size nb) nb,
        Component.bitsBE (Nat.size nh) nh, Component.bitsBE (Nat.size Np) Np, Component.bitsBE (Nat.size Kp) Kp, X, L] :
          Store 56) ≤
        2600000 * ((X.length + 1 + RF S k * NF S k * NF S k * KF S k +
            OutTM.oe₁ (mbF S k) (KF S k) (addrF S) (NF S k) Kp) *
          (X.length + L.length + RF S k * NF S k * (KF S k + Kp) + Nat.size S + Nat.size k +
            Nat.size Nx + Nat.size W + Nat.size nb + Nat.size nh + Nat.size Np + Nat.size Kp + 1)) ∧
      (X.length + 1 + RF S k * NF S k * NF S k * KF S k +
            OutTM.oe₁ (mbF S k) (KF S k) (addrF S) (NF S k) Kp) *
          (X.length + L.length + RF S k * NF S k * (KF S k + Kp) + Nat.size S + Nat.size k +
            Nat.size Nx + Nat.size W + Nat.size nb + Nat.size nh + Nat.size Np + Nat.size Kp + 1) ≤
        2600000 * exactTime prog (ofList [Component.bitsBE (Nat.size S) S, Component.bitsBE (Nat.size k) k,
          Component.bitsBE (Nat.size Nx) Nx, Component.bitsBE (Nat.size W) W, Component.bitsBE (Nat.size nb) nb,
          Component.bitsBE (Nat.size nh) nh, Component.bitsBE (Nat.size Np) Np, Component.bitsBE (Nat.size Kp) Kp, X,
          L] : Store 56) :=
  time_bounds' S k Nx W nb nh Np Kp X L

end ParseTM

end SigabaNeo.ComponentMachines.ExpLUTParse
