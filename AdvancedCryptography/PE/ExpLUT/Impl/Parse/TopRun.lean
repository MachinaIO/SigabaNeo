import PE.ExpLUT.Impl.Parse.Top
import SigabaNeoStd.Machines.ComponentMachine.RingParser.SpecRing

/-!
# The parsing machine: the stores between the phases

The stores of `ParseTM.prog` at the phase boundaries, as `ofList` lists of explicit words
(`run_dimsPh`, `run_ballast`, `run_cellsPh`, `run_pass1Ph`, `run_pass2Ph`, `run_outPh`,
`run_finP`), and the semantics of the whole machine (`run_prog`).
-/

namespace SigabaNeo.ComponentMachines.ExpLUTParse

open SigabaNeo.ComponentMachines.RingParser

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.Circuit

namespace ParseTM

/-- A relabelled store is a list store once both the image and the rest agree with it. -/
theorem extend_eq_ofList {n k : ℕ} {u : Fin n → Fin k} (hu : Function.Injective u) (v : Store n)
    (s : Store k) (l : List (List Bool)) (h1 : ∀ i, v i = (ofList l : Store k) (u i))
    (h2 : ∀ t, (∀ m, u m ≠ t) → s t = (ofList l : Store k) t) :
    Function.extend u v s = ofList l := by
  funext t
  by_cases ht : ∃ m, u m = t
  · obtain ⟨m, rfl⟩ := ht
    rw [hu.extend_apply, h1]
  · rw [Function.extend_apply' _ _ _ ht]
    exact h2 t fun m hm => ht ⟨m, hm⟩

/-- `1^n`. -/
abbrev r (n : ℕ) : List Bool := List.replicate n true

section Stores

variable (S k Nx W nb nh Np Kp : ℕ) (X L : List Bool)

/-- The parameter words. -/
def P : List (List Bool) :=
  [DimsTM.pw S, DimsTM.pw k, DimsTM.pw Nx, DimsTM.pw W, DimsTM.pw nb, DimsTM.pw nh, DimsTM.pw Np,
    DimsTM.pw Kp]

/-- The unary words of the dimensions. -/
def U : List (List Bool) :=
  [r (NF S k), r (KF S k), r (RF S k), r (mbF S k + KF S k), r (addrF S * 2), r Kp]

/-- The start. -/
def l0 : List (List Bool) := P S k Nx W nb nh Np Kp ++ [X, L]

/-- After the dimensions. -/
def l1 : List (List Bool) := P S k Nx W nb nh Np Kp ++ [X, L] ++ U S k Kp

/-- The ballast word. -/
def bal : List Bool := r (RF S k * NF S k * (KF S k + Kp))

/-- After the ballast. -/
def l2 : List (List Bool) := l1 S k Nx W nb nh Np Kp X L ++ [[], [], [], [], [], [], bal S k Kp]

/-- The cell word. -/
def cl : List Bool := cellsOf (X.take (bitsVal L)) (X.drop (bitsVal L))

/-- The read pass. -/
def rr : List (List (List Bool)) × List (List Bool) := p1 (RF S k) (NF S k) (KF S k) (cl X L)

/-- The words of the read pass. -/
def OA : List Bool := ((rr S k X L).1.map List.flatten).flatten

/-- The words of the read pass. -/
def OB : List Bool := (rr S k X L).2.flatten

/-- The coefficient registers. -/
def aR : List (List Bool) := aOut (NF S k) (rr S k X L).1

/-- The value registers. -/
def vR : List (List Bool) := bOut (rr S k X L).2

/-- The verdict. -/
def ok : Bool := checkOk (NF S k) (rr S k X L).1 (rr S k X L).2 (cl X L)

/-- The port words. -/
def outs (p : ℕ) : List Bool :=
  OutTM.outW (mbF S k) (KF S k) (addrF S) (NF S k) Kp (aR S k X L) (vR S k X L) (ok S k X L) p

/-- After the cells. -/
def l3 : List (List Bool) :=
  l1 S k Nx W nb nh Np Kp X L ++ [cl X L, [], [], [], [], [], bal S k Kp]

/-- After the read pass. -/
def l4 : List (List Bool) :=
  l1 S k Nx W nb nh Np Kp X L ++ [cl X L, OA S k X L, OB S k X L, [], [], [], bal S k Kp]

/-- After the check pass. -/
def l5 : List (List Bool) :=
  l1 S k Nx W nb nh Np Kp X L ++ [cl X L, OA S k X L, OB S k X L, (aR S k X L).flatten,
    (vR S k X L).flatten, [ok S k X L], bal S k Kp]

/-- After the output phase. -/
def l6 : List (List Bool) :=
  l1 S k Nx W nb nh Np Kp X L ++ [cl X L, OA S k X L, OB S k X L, [], [], [], bal S k Kp, [],
    outs S k Kp X L 0, outs S k Kp X L 1, outs S k Kp X L 2, outs S k Kp X L 3,
    outs S k Kp X L 4, outs S k Kp X L 5]

/-- The end. -/
def lf : List (List Bool) := (List.range 6).map (outs S k Kp X L)

end Stores

theorem comp_l0 (S k Nx W nb nh Np Kp : ℕ) (X L : List Bool) :
    (ofList (l0 S k Nx W nb nh Np Kp X L) : Store 56) ∘ uD =
      ofList [DimsTM.pw S, DimsTM.pw k, DimsTM.pw Kp] := by
  funext i; fin_cases i <;> rfl

theorem run_copy00 (l : List (List Bool)) :
    run (.prim (.copy 0 0)) (ofList l : Store 16) = ofList l := Function.update_eq_self _ _

theorem run_dimsPh (S k Nx W nb nh Np Kp : ℕ) (X L : List Bool) :
    run dimsPh (ofList (l0 S k Nx W nb nh Np Kp X L)) = ofList (l1 S k Nx W nb nh Np Kp X L) := by
  rw [dimsPh, run_map uD_inj, comp_l0, run_seq, run_copy00, DimsTM.run_dimsP]
  refine extend_eq_ofList uD_inj _ _ _ (fun i => ?_) (fun t ht => ?_)
  · fin_cases i <;> rfl
  · fin_cases t <;> first | rfl | exact absurd ht (by decide)

theorem run_ballast (S k Nx W nb nh Np Kp : ℕ) (X L : List Bool) :
    run ballast (ofList (l1 S k Nx W nb nh Np Kp X L)) = ofList (l2 S k Nx W nb nh Np Kp X L) := by
  simp only [ballast, seqs, run_seq]
  rw [run_mulU' (a := 12) (b := 10) (d := 23) (c := 30) (t := 31) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl rfl]
  rw [run_mulU' (a := 23) (b := 11) (d := 22) (c := 30) (t := 31) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl rfl]
  rw [run_mulU' (a := 23) (b := 15) (d := 22) (c := 30) (t := 31) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl rfl]
  funext t
  fin_cases t <;> first | rfl | simp [l1, l2, P, U, bal, run_prim, Prim.apply, mul_add]

section Phases

variable (S k Nx W nb nh Np Kp : ℕ) (X L : List Bool)

theorem comp_l2 : (ofList (l2 S k Nx W nb nh Np Kp X L) : Store 56) ∘ uC = ofList [X, L] := by
  funext i; fin_cases i <;> rfl

theorem run_cellsPh :
    run (map uC CellsTM.cellsP) (ofList (l2 S k Nx W nb nh Np Kp X L)) =
      ofList (l3 S k Nx W nb nh Np Kp X L) := by
  rw [run_map uC_inj, comp_l2, CellsTM.run_cellsP]
  refine extend_eq_ofList uC_inj _ _ _ (fun i => ?_) (fun t ht => ?_)
  · fin_cases i <;> rfl
  · fin_cases t <;> first | rfl | exact absurd ht (by decide)

theorem comp_l3 : (ofList (l3 S k Nx W nb nh Np Kp X L) : Store 56) ∘ u1 =
    ofList [cl X L, r (RF S k), r (NF S k), r (KF S k)] := by
  funext i; fin_cases i <;> rfl

theorem blank_s1 (S k : ℕ) (X L : List Bool) (i : Fin 16) (hi : 4 ≤ i.val) :
    (ofList [cl X L, r (RF S k), r (NF S k), r (KF S k)] : Store 16) i = [] := by
  fin_cases i <;> first | rfl | exact absurd hi (by decide)

theorem run_pass1Ph :
    run (map u1 pass1) (ofList (l3 S k Nx W nb nh Np Kp X L)) =
      ofList (l4 S k Nx W nb nh Np Kp X L) := by
  rw [run_map u1_inj, comp_l3, run_pass1 (m := RF S k) (N := NF S k) (K := KF S k) _ (by simp) (by simp) (by simp)
    (blank_s1 S k X L)]
  refine extend_eq_ofList u1_inj _ _ _ (fun i => ?_) (fun t ht => ?_)
  · fin_cases i <;> rfl
  · fin_cases t <;> first | rfl | exact absurd ht (by decide)

theorem comp_l4 : (ofList (l4 S k Nx W nb nh Np Kp X L) : Store 56) ∘ u2 =
    ofList [cl X L, r (RF S k), r (NF S k), r (KF S k), OA S k X L, OB S k X L] := by
  funext i; fin_cases i <;> rfl

theorem run_pass2Ph :
    run (map u2 pass2) (ofList (l4 S k Nx W nb nh Np Kp X L)) =
      ofList (l5 S k Nx W nb nh Np Kp X L) := by
  obtain ⟨hN1, -⟩ := dim_bounds S k
  obtain ⟨h1, h2, h3, h4, h5⟩ := shape_p1 (RF S k) (NF S k) (KF S k) (cl X L)
  rw [run_map u2_inj, comp_l4, run_pass2 _ (RF S k) (NF S k) (KF S k) (rr S k X L).1 (rr S k X L).2 (by simp) (by simp)
    (by simp) hN1 h1 (fun r0 hr => ⟨h2 r0 hr, h3 r0 hr⟩) h4 h5 rfl rfl
    (fun i hi => by fin_cases i <;> first | rfl | exact absurd hi (by decide))]
  refine extend_eq_ofList u2_inj _ _ _ (fun i => ?_) (fun t ht => ?_)
  · fin_cases i <;> rfl
  · fin_cases t <;> first | rfl | exact absurd ht (by decide)

/-- The block store of the output phase. -/
def sO : Store 27 :=
  ofList [[], [], [], [], [], [], (aR S k X L).flatten, (vR S k X L).flatten, [ok S k X L],
    r (NF S k), r (KF S k), r Kp, r (mbF S k + KF S k), r (addrF S * 2), r (RF S k)]

theorem blkIn :
    OutTM.BlkIn (mbF S k) (KF S k) (addrF S) (NF S k) Kp (aR S k X L) (vR S k X L) (ok S k X L)
      (sO S k Kp X L) := by
  obtain ⟨hN1, -, -, -, -, -, -, -, hK1, -⟩ := dim_bounds S k
  obtain ⟨h1, h2, h3, h4, h5⟩ := shape_p1 (RF S k) (NF S k) (KF S k) (cl X L)
  have h2K : 2 ≤ 2 ^ KF S k :=
    (Nat.pow_le_pow_right (by norm_num) hK1 : 2 ^ 1 ≤ 2 ^ KF S k)
  have : NeZero (2 ^ KF S k - 1) := ⟨by omega⟩
  have hR : RF S k = mbF S k + KF S k + 1 + KF S k * (2 * addrF S) + KF S k * (2 * addrF S) := by
    unfold RF; ring
  exact
    { regsA := fun x hx => (aOut_reg _ _ _ h2 h3 x hx).1
      regsV := fun x hx => (bOut_reg _ _ h5 x hx).1
      lenA := (length_aOut _ _ _ h1).trans (by rw [hR])
      lenV := (length_bOut _ _ _ h4).trans (by rw [hR])
      hK := hK1
      out := fun i hi => by fin_cases i <;> first | rfl | exact absurd hi (by decide)
      A := rfl
      V := rfl
      OK := rfl
      uN := by simp [sO]
      uK := by simp [sO]
      uKp := by simp [sO]
      umk := by simp [sO]
      ub := by simp [sO]; ring
      blank := fun i hi => by fin_cases i <;> first | rfl | exact absurd hi (by decide) }

theorem comp_l5 : (ofList (l5 S k Nx W nb nh Np Kp X L) : Store 56) ∘ uO = sO S k Kp X L := by
  funext i; fin_cases i <;> rfl

theorem run_outPh :
    run (map uO OutTM.blk) (ofList (l5 S k Nx W nb nh Np Kp X L)) =
      ofList (l6 S k Nx W nb nh Np Kp X L) := by
  rw [run_map uO_inj, comp_l5, OutTM.run_blk (blkIn S k Kp X L)]
  refine extend_eq_ofList uO_inj _ _ _ (fun i => ?_) (fun t ht => ?_)
  · fin_cases i <;> rfl
  · fin_cases t <;> first | rfl | exact absurd ht (by decide)

theorem run_finP :
    run finP (ofList (l6 S k Nx W nb nh Np Kp X L)) = ofList (lf S k Kp X L) := by
  funext t
  fin_cases t <;> rfl

theorem run_prog' :
    run prog (ofList (l0 S k Nx W nb nh Np Kp X L)) = ofList (lf S k Kp X L) := by
  simp only [prog, rest, seqs, run_seq]
  rw [run_dimsPh, run_ballast, run_cellsPh, run_pass1Ph, run_pass2Ph, run_outPh, run_finP]

end Phases

/-- **The semantics of the parsing machine.** From the parameter words, the input bits `X` and the
length word `L`, it leaves the six port words on the tapes `0–5` and blanks everywhere else. -/
theorem run_prog (S k Nx W nb nh Np Kp : ℕ) (X L : List Bool) :
    run prog (ofList [Component.bitsBE (Nat.size S) S, Component.bitsBE (Nat.size k) k,
      Component.bitsBE (Nat.size Nx) Nx, Component.bitsBE (Nat.size W) W, Component.bitsBE (Nat.size nb) nb,
      Component.bitsBE (Nat.size nh) nh, Component.bitsBE (Nat.size Np) Np, Component.bitsBE (Nat.size Kp) Kp, X, L] :
        Store 56) =
      ofList ((List.range 6).map fun p =>
        OutTM.outW (mbF S k) (KF S k) (addrF S) (NF S k) Kp
          (aOut (NF S k) (p1 (RF S k) (NF S k) (KF S k)
            (cellsOf (X.take (bitsVal L)) (X.drop (bitsVal L)))).1)
          (bOut (p1 (RF S k) (NF S k) (KF S k)
            (cellsOf (X.take (bitsVal L)) (X.drop (bitsVal L)))).2)
          (checkOk (NF S k) (p1 (RF S k) (NF S k) (KF S k)
              (cellsOf (X.take (bitsVal L)) (X.drop (bitsVal L)))).1
            (p1 (RF S k) (NF S k) (KF S k) (cellsOf (X.take (bitsVal L)) (X.drop (bitsVal L)))).2
            (cellsOf (X.take (bitsVal L)) (X.drop (bitsVal L)))) p) :=
  run_prog' S k Nx W nb nh Np Kp X L

end ParseTM

end SigabaNeo.ComponentMachines.ExpLUTParse
